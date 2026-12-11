import ConformalDimension.Marks.Paths
import HigherDimLQGMetric.Config.Geometry

/-!
# (M3): the marks dominate the shell quantities (packet PB7, blueprint B §B6, blueprint A §A2.4)

Deterministic. Fix a continuous length metric `D` on `ℝ^d` (the rooted metric of the environment; `d ≥ 2`) and a phase
`Θ`. The physical shells are at `physR Θ j = ρ e^{j+Θ} = e^{j + (Θ + 4)}` (so blueprint A's SH4 applies with the phase
`Θ + 4`); the cell `k` is seen from the scale `cellScale Θ k = e^{k+Θ}`, and the cell mark with normalization `e^ℓ`
is `cellMark D Θ k ℓ = markInt (x, y ↦ e^ℓ D(e^{k+Θ} x, e^{k+Θ} y))`. For the environment, the local mark `M(t)` with
`t ∈ (k − 1 + Θ, k + Θ]` (anchor `k + Θ`) equals the cell mark with `ℓ = −ξ w(t)`, `e^{−ℓ} = Z(t)` (`Marks.Link`).

Physical objects (choices from `D` only): the shell paths `physPath D Θ j` (near-minimal curves from `∂B(0, s_j)` to
`∂B(0, s_{j+2})` inside `ann(s_j/2, 2s_{j+2})`, truncated at `∂B(0, s_{j+2})`), `physLam D Θ j` (`Λ_j`, twice the
crossing cost), `physU D Θ j` (`U_j`, the around cost of shell `j`), the connectors `physConn D Θ k` (from `P_k` to
`P_{k+1}` inside `ann(s_{k+1}/2, 2s_{k+2})`) and the thin-band sets `thinSet D Θ k = P_k ∪ connector_k`.

Main results (`ℓ` arbitrary, `M = cellMark D Θ k ℓ`):
* `isShellChain_physPath`: `IsShellChain D 0 (physR Θ) (physPath D Θ) (physLam D Θ) (physU D Θ)` (SH3's hypotheses);
* (M3)(a) `ofReal (e^{−ℓ}) ≤ M · Cross_D(0; s_{k−1}, s_k)`;
* (M3)(b) `Λ_{k+2} + 2U_{k+2} ≤ e^{−ℓ} M`;
* (M3)(c) `D(x, y) ≤ e^{−ℓ} M` for `x, y ∈ thinSet k`;
* (M3)(d) `e^{−ℓ} ≤ M · diam_D Σ_v(0)` whenever `thinSet k` meets the hull sphere `Σ_v(0)` (`v > 0`; `D` proper);
* the chain structure of the thin-band sets (preconnected, consecutive ones meet, `thinSet k ⊆ {s_k/2 ≤ |x| ≤ 2s_{k+2}}`).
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

/-! ### Physical shells and cells -/

/-- The physical shell radius `ρ e^{j+Θ} = e^{j + (Θ + 4)}`. -/
def physR (Θ : ℝ) (j : ℤ) : ℝ := Real.exp (j + (Θ + 4))

/-- The start scale `e^{k+Θ}` of the physical cell `k`. -/
def cellScale (Θ : ℝ) (k : ℤ) : ℝ := Real.exp (k + Θ)

theorem physR_pos (Θ : ℝ) (j : ℤ) : 0 < physR Θ j := Real.exp_pos _

theorem cellScale_pos (Θ : ℝ) (k : ℤ) : 0 < cellScale Θ k := Real.exp_pos _

theorem physR_lt (Θ : ℝ) {i j : ℤ} (h : i < j) : physR Θ i < physR Θ j :=
  Real.exp_lt_exp.2 (by have : (i : ℝ) < j := by exact_mod_cast h
                        linarith)

theorem cellScale_mul_shellR (Θ : ℝ) (k i : ℤ) : cellScale Θ k * shellR i = physR Θ (k + i) := by
  simp only [cellScale, shellR, shellRho, physR, ← Real.exp_add]
  congr 1; push_cast; ring

theorem cellScale_mul_markA (Θ : ℝ) (k : ℤ) : cellScale Θ k * markA = physR Θ k / 2 := by
  rw [markA, ← shellR_zero, mul_div_assoc', cellScale_mul_shellR, add_zero]

/-- `σ • ann c a b = ann (σ c) (σ a) (σ b)` for `σ > 0`. -/
theorem smul_ann {σ : ℝ} (hσ : 0 < σ) (c : Rd d) (a b : ℝ) :
    σ • ann c a b = ann (σ • c) (σ * a) (σ * b) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [ann, mem_ofPred_eq] at hy ⊢
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
    exact ⟨mul_lt_mul_of_pos_left hy.1 hσ, mul_lt_mul_of_pos_left hy.2 hσ⟩
  · intro hx
    refine ⟨σ⁻¹ • x, ?_, smul_inv_smul₀ hσ.ne' x⟩
    simp only [ann, mem_ofPred_eq] at hx ⊢
    have e : σ⁻¹ • x - c = σ⁻¹ • (x - σ • c) := by rw [smul_sub, inv_smul_smul₀ hσ.ne']
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hσ)]
    constructor
    · rw [lt_inv_mul_iff₀ hσ]; exact hx.1
    · rw [inv_mul_lt_iff₀ hσ]; exact hx.2

/-! ### Physical domains -/

/-- Shell-path domain `ann(s_j/2, 2s_{j+2})`. -/
def physWB (Θ : ℝ) (j : ℤ) : Set (Rd d) := ann 0 (physR Θ j / 2) (2 * physR Θ (j + 2))

/-- Around domain of shell `j`: `ann(s_j/2, 2s_{j+1})`. -/
def physWC (Θ : ℝ) (j : ℤ) : Set (Rd d) := ann 0 (physR Θ j / 2) (2 * physR Θ (j + 1))

theorem smul_annB1 (Θ : ℝ) (k : ℤ) : cellScale Θ k • annB1 d = physWB Θ k := by
  rw [annB1, smul_ann (cellScale_pos Θ k), smul_zero, physWB, mul_div_assoc', cellScale_mul_shellR,
    mul_left_comm, cellScale_mul_shellR, add_zero]

theorem smul_annB2 (Θ : ℝ) (k : ℤ) : cellScale Θ k • annB2 d = physWB Θ (k + 2) := by
  rw [annB2, smul_ann (cellScale_pos Θ k), smul_zero, physWB, mul_div_assoc', cellScale_mul_shellR,
    mul_left_comm, cellScale_mul_shellR, add_assoc]
  norm_num

theorem smul_annC1 (Θ : ℝ) (k : ℤ) : cellScale Θ k • annC1 d = physWC Θ (k + 1) := by
  rw [annC1, smul_ann (cellScale_pos Θ k), smul_zero, physWC, mul_div_assoc', cellScale_mul_shellR,
    mul_left_comm, cellScale_mul_shellR, add_assoc]
  norm_num

theorem smul_annC2 (Θ : ℝ) (k : ℤ) : cellScale Θ k • annC2 d = physWC Θ (k + 2) := by
  rw [annC2, smul_ann (cellScale_pos Θ k), smul_zero, physWC, mul_div_assoc', cellScale_mul_shellR,
    mul_left_comm, cellScale_mul_shellR, add_assoc]
  norm_num

/-! ### Cell metrics and physical costs -/

/-- The cell metric `(x, y) ↦ e^ℓ D(e^{k+Θ} x, e^{k+Θ} y)`. -/
def cellMetric (D : ContMetric d) (Θ : ℝ) (k : ℤ) (ℓ : ℝ) : ContMetric d :=
  normMetric D (cellScale_pos Θ k) (Real.exp_pos ℓ)

/-- **The cell mark** (unit mark of the cell metric). -/
def cellMark (D : ContMetric d) (Θ : ℝ) (k : ℤ) (ℓ : ℝ) : ℝ≥0∞ := markInt (cellMetric D Θ k ℓ)

/-- Physical crossing cost of the shell path `j`. -/
def physCross (D : ContMetric d) (Θ : ℝ) (j : ℤ) : ℝ≥0∞ :=
  sphInf (D.internal (physWB Θ j)) 0 (physR Θ j) (physR Θ (j + 2))

/-- Physical around cost of the shell `j` (measured in the coordinates of the cell `j − 2`). -/
def physAround (D : ContMetric d) (Θ : ℝ) (j : ℤ) : ℝ≥0∞ :=
  aroundRaw ((cellMetric D Θ (j - 2) 0).internal (annC2 d)) 0 (shellR 2) (shellR 3)

/-- Connector cost of the cell `k` (around cost of the shell `k + 1`, measured in the coordinates of the cell `k`). -/
def connCost (D : ContMetric d) (Θ : ℝ) (k : ℤ) : ℝ≥0∞ :=
  aroundRaw ((cellMetric D Θ k 0).internal (annC1 d)) 0 (shellR 1) (shellR 2)

theorem isLength_cellMetric {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (k : ℤ) (ℓ : ℝ) :
    (cellMetric D Θ k ℓ).IsLength :=
  isLength_normMetric hL _ _

theorem internal_cellMetric (D : ContMetric d) (Θ : ℝ) (k : ℤ) (ℓ : ℝ) (V : Set (Rd d)) (x y : Rd d) :
    (cellMetric D Θ k ℓ).internal V x y = ENNReal.ofReal (Real.exp ℓ) * (cellMetric D Θ k 0).internal V x y := by
  rw [cellMetric, cellMetric, internal_normMetric, internal_normMetric, Real.exp_zero, ENNReal.ofReal_one, one_mul]

theorem sphInf_cellMetric_B1 (D : ContMetric d) (Θ : ℝ) (k : ℤ) (ℓ : ℝ) :
    sphInf ((cellMetric D Θ k ℓ).internal (annB1 d)) 0 (shellR 0) (shellR 2) =
      ENNReal.ofReal (Real.exp ℓ) * physCross D Θ k := by
  rw [cellMetric, sphInf_normMetric, smul_annB1, cellScale_mul_shellR, cellScale_mul_shellR, add_zero, physCross]

theorem sphInf_cellMetric_B2 (D : ContMetric d) (Θ : ℝ) (k : ℤ) (ℓ : ℝ) :
    sphInf ((cellMetric D Θ k ℓ).internal (annB2 d)) 0 (shellR 2) (shellR 4) =
      ENNReal.ofReal (Real.exp ℓ) * physCross D Θ (k + 2) := by
  rw [cellMetric, sphInf_normMetric, smul_annB2, cellScale_mul_shellR, cellScale_mul_shellR, physCross,
    add_assoc]
  norm_num

theorem aroundRaw_cellMetric (D : ContMetric d) (Θ : ℝ) (k : ℤ) (ℓ : ℝ) (V : Set (Rd d)) (c : Rd d)
    (r₁ r₂ : ℝ) :
    aroundRaw ((cellMetric D Θ k ℓ).internal V) c r₁ r₂ =
      ENNReal.ofReal (Real.exp ℓ) * aroundRaw ((cellMetric D Θ k 0).internal V) c r₁ r₂ := by
  have h0 : ENNReal.ofReal (Real.exp ℓ) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos ℓ)).ne'
  simp only [aroundRaw, internal_cellMetric D Θ k ℓ, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]

theorem aroundRaw_cellMetric_C2 (D : ContMetric d) (Θ : ℝ) (k : ℤ) (ℓ : ℝ) :
    aroundRaw ((cellMetric D Θ k ℓ).internal (annC2 d)) 0 (shellR 2) (shellR 3) =
      ENNReal.ofReal (Real.exp ℓ) * physAround D Θ (k + 2) := by
  rw [aroundRaw_cellMetric, physAround, add_sub_cancel_right]

theorem aroundRaw_cellMetric_C1 (D : ContMetric d) (Θ : ℝ) (k : ℤ) (ℓ : ℝ) :
    aroundRaw ((cellMetric D Θ k ℓ).internal (annC1 d)) 0 (shellR 1) (shellR 2) =
      ENNReal.ofReal (Real.exp ℓ) * connCost D Θ k := by
  rw [aroundRaw_cellMetric, connCost]

/-! ### Positivity and finiteness -/

/-- Some dense point is nonzero (`d ≥ 1`). -/
theorem exists_denseSeq_ne_zero (hd : 0 < d) : ∃ i, TopologicalSpace.denseSeq (Rd d) i ≠ 0 := by
  have := Hull.nontrivial_rd hd
  obtain ⟨x, hx⟩ := exists_ne (0 : Rd d)
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq (Rd d)).exists_dist_lt x (norm_pos_iff.2 hx)
  refine ⟨i, fun h => ?_⟩
  rw [h, dist_zero_right] at hi
  exact lt_irrefl _ hi

theorem ofReal_cross_le_acrossDist (D : ContMetric d) (c : Rd d) (r₁ r₂ : ℝ) :
    ENNReal.ofReal (Hull.cross D c r₁ r₂) ≤ acrossDist D c r₁ r₂ :=
  le_iInf₂ fun u hu => le_iInf₂ fun v hv => ENNReal.ofReal_le_ofReal (Hull.cross_le
    (by rw [← dist_eq_norm, mem_sphere.1 hu]) (by rw [← dist_eq_norm, mem_sphere.1 hv]))

/-- `sphInf` of an internal metric between distinct spheres is positive (`d ≥ 1`). -/
theorem sphInf_internal_pos (hd : 0 < d) (D : ContMetric d) (V : Set (Rd d)) (c : Rd d) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) : 0 < sphInf (D.internal V) c r₁ r₂ :=
  (ENNReal.ofReal_pos.2 (Hull.cross_pos (D := D) hd c hr₁ h12)).trans_le
    ((ofReal_cross_le_acrossDist D c r₁ r₂).trans (acrossDist_le_sphInf D V c hr₁ (hr₁.trans h12.le)))

/-- `sphInf` of the internal metric of a length metric on a connected open annulus containing the spheres is
finite. -/
theorem sphInf_internal_lt_top (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) {c : Rd d} {a b r₁ r₂ : ℝ}
    (ha : 0 < a) (hab : a < b) (h1 : a < r₁) (h2 : r₂ < b) (h12 : r₁ ≤ r₂) :
    sphInf (D.internal (ann c a b)) c r₁ r₂ < ⊤ := by
  obtain ⟨i, hi⟩ := exists_denseSeq_ne_zero (d := d) (by omega)
  refine (sphInf_le_apply' _ c r₁ r₂ hi hi).trans_lt (lt_top_iff_ne_top.2 ?_)
  have hmem : ∀ r, a < r → r < b → c + r • sphPt i ∈ ann c a b := fun r hr1 hr2 => by
    simp only [ann, mem_ofPred_eq, add_sub_cancel_left, norm_smul, norm_sphPt hi, mul_one, Real.norm_eq_abs,
      abs_of_pos (ha.trans hr1)]
    exact ⟨hr1, hr2⟩
  exact D.internal_ne_top_of_isPreconnected hL (isOpen_ann c a b)
    (config_isConnected_ann hd c ha hab).isPreconnected (hmem r₁ h1 (h12.trans_lt h2)) (hmem r₂ (h1.trans_le h12) h2)

/-- `aroundRaw` of the internal metric of a length metric on an open `V` containing the closed annulus, with
`D(·,·;V)` finite on `V`, is finite. -/
theorem aroundRaw_lt_top {D : ContMetric d} (hL : D.IsLength) {V : Set (Rd d)} (hV : IsOpen V) {c : Rd d}
    {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) (hAV : annCl c r₁ r₂ ⊆ V) (hfin : ∀ x ∈ V, ∀ y ∈ V, D.internal V x y ≠ ⊤) :
    aroundRaw (D.internal V) c r₁ r₂ < ⊤ := by
  have hK : IsCompact (annCl c r₁ r₂) := by
    refine (isCompact_closedBall c r₂).of_isClosed_subset (isClosed_annCl c r₁ r₂) fun x hx => ?_
    rw [mem_closedBall, dist_eq_norm]; exact hx.2
  have hcont : ContinuousOn (fun p : Rd d × Rd d => D.internal V p.1 p.2) (annCl c r₁ r₂ ×ˢ annCl c r₁ r₂) :=
    (D.continuousOn_internal hL hV).mono (prod_mono hAV hAV)
  rcases (annCl c r₁ r₂).eq_empty_or_nonempty with hKe | hKne
  · -- no crossings
    have hQ : ∀ Q : crossDense c r₁ r₂, False := fun Q => by
      have h := CrossPath.mem_annCl h12 Q.1.2 0
      rw [hKe] at h
      exact h
    have h0 : aroundRaw (D.internal V) c r₁ r₂ = 0 := by
      unfold aroundRaw
      exact ENNReal.iSup_eq_zero.2 fun Q => (hQ Q).elim
    rw [h0]; exact ENNReal.zero_lt_top
  obtain ⟨p, hp, hmax⟩ := (hK.prod hK).exists_isMaxOn (hKne.prod hKne) hcont
  have hpfin : D.internal V p.1 p.2 < ⊤ := lt_top_iff_ne_top.2 (hfin _ (hAV hp.1) _ (hAV hp.2))
  refine lt_of_le_of_lt ?_ hpfin
  unfold aroundRaw
  refine iSup_le fun Q => iSup_le fun P => ?_
  have hh : ((1 / 2 : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine (iInf_le_of_le (1 / 2 : ℚ) (iInf_le_of_le hh (iInf_le_of_le (1 / 2 : ℚ)
    (iInf_le_of_le hh le_rfl)))).trans ?_
  have hmem : ((Q.1.1 (qPt (1 / 2 : ℚ) hh), P.1.1 (qPt (1 / 2 : ℚ) hh)) : Rd d × Rd d) ∈
      annCl c r₁ r₂ ×ˢ annCl c r₁ r₂ := ⟨CrossPath.mem_annCl h12 Q.1.2 _, CrossPath.mem_annCl h12 P.1.2 _⟩
  exact isMaxOn_iff.1 hmax _ hmem

theorem physCross_pos (hd : 0 < d) (D : ContMetric d) (Θ : ℝ) (j : ℤ) : 0 < physCross D Θ j :=
  sphInf_internal_pos hd D _ 0 (physR_pos Θ j).le (physR_lt Θ (by omega))

theorem physCross_lt_top (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (j : ℤ) :
    physCross D Θ j < ⊤ := by
  have h1 := physR_pos Θ j
  have h2 := physR_lt Θ (show j < j + 2 by omega)
  exact sphInf_internal_lt_top hd hL (by positivity) (by linarith) (by linarith) (by linarith) h2.le

/-- Internal metrics of a length metric on a connected open annulus are finite on it. -/
theorem internal_ann_ne_top (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) {c : Rd d} {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : ∀ x ∈ ann c a b, ∀ y ∈ ann c a b, D.internal (ann c a b) x y ≠ ⊤ := fun _ hx _ hy =>
  D.internal_ne_top_of_isPreconnected hL (isOpen_ann c a b) (config_isConnected_ann hd c ha hab).isPreconnected hx hy

theorem physAround_lt_top (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (j : ℤ) :
    physAround D Θ j < ⊤ := by
  have h2 := shellR_pos 2
  have h23 := shellR_lt (show (2 : ℤ) < 3 by norm_num)
  exact aroundRaw_lt_top (isLength_cellMetric hL Θ (j - 2) 0) isOpen_annC2 h23.le
    (annCl_subset_ann (by linarith) (by linarith))
    (internal_ann_ne_top hd (isLength_cellMetric hL Θ (j - 2) 0) (by positivity) (by linarith))

theorem connCost_lt_top (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (k : ℤ) :
    connCost D Θ k < ⊤ := by
  have h1 := shellR_pos 1
  have h12 := shellR_lt (show (1 : ℤ) < 2 by norm_num)
  exact aroundRaw_lt_top (isLength_cellMetric hL Θ k 0) isOpen_annC1 h12.le
    (annCl_subset_ann (by linarith) (by linarith))
    (internal_ann_ne_top hd (isLength_cellMetric hL Θ k 0) (by positivity) (by linarith))

/-! ### The shell paths -/

/-- The defining properties of the shell path `P_j`. -/
def IsPhysPath (D : ContMetric d) (Θ : ℝ) (j : ℤ) (P : ℝ → Rd d) : Prop :=
  ContinuousOn P (Icc 0 1) ∧ ‖P 0‖ = physR Θ j ∧ ‖P 1‖ = physR Θ (j + 2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, P t ∈ physWB Θ j ∧ ‖P t‖ ≤ physR Θ (j + 2)) ∧ D.len P 0 1 < 2 * physCross D Θ j

open Classical in
/-- **The shell path** `P_j` (a choice; junk if none exists). -/
def physPath (D : ContMetric d) (Θ : ℝ) (j : ℤ) : ℝ → Rd d :=
  if h : ∃ P, IsPhysPath D Θ j P then h.choose else fun _ => 0

theorem exists_isPhysPath (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (j : ℤ) :
    ∃ P, IsPhysPath D Θ j P := by
  have hpos := physCross_pos (by omega) D Θ j
  have hfin := physCross_lt_top hd hL Θ j
  have hlt : physCross D Θ j < 2 * physCross D Θ j := by
    rw [two_mul]; exact ENNReal.lt_add_right hfin.ne hpos.ne'
  exact exists_shellPath (physR_pos Θ j).le (physR_lt Θ (by omega)) hlt

theorem isPhysPath_physPath (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (j : ℤ) :
    IsPhysPath D Θ j (physPath D Θ j) := by
  have h := exists_isPhysPath hd hL Θ j
  rw [physPath, dite_eq_left h]
  exact h.choose_spec

/-- `Λ_j`: twice the physical crossing cost. -/
def physLam (D : ContMetric d) (Θ : ℝ) (j : ℤ) : ℝ := 2 * (physCross D Θ j).toReal

/-- `U_j`: the physical around cost of the shell `j`. -/
def physU (D : ContMetric d) (Θ : ℝ) (j : ℤ) : ℝ := (physAround D Θ j).toReal

/-! ### Connections through the around functional -/

theorem cellMetric_apply (D : ContMetric d) (Θ : ℝ) (k : ℤ) (ℓ : ℝ) (x y : Rd d) :
    (cellMetric D Θ k ℓ).1 (x, y) = Real.exp ℓ * D.1 (cellScale Θ k • x, cellScale Θ k • y) :=
  normMetric_apply D _ _ x y

/-- An `IsShellCrossing` as a crossing on `[0, 1]`. -/
def crossOfShell {c : Rd d} {r₁ r₂ : ℝ} {Q : ℝ → Rd d} (hQ : IsShellCrossing c r₁ r₂ Q) : C(unitInterval, Rd d) :=
  ⟨fun u => Q u, hQ.cont.comp_continuous continuous_subtype_val fun u => u.2⟩

theorem crossOfShell_mem {c : Rd d} {r₁ r₂ : ℝ} {Q : ℝ → Rd d} (hQ : IsShellCrossing c r₁ r₂ Q) :
    crossOfShell hQ ∈ CrossPath c r₁ r₂ := by
  refine ⟨?_, ?_, fun t ht0 ht1 => hQ.inside ⟨ht0, ht1⟩⟩
  · have h := hQ.start; rw [mem_sphere, dist_eq_norm] at h; exact h
  · have h := hQ.finish; rw [mem_sphere, dist_eq_norm] at h; exact h

/-- **Scaled connection.** Two physical crossings of `{σr₁ ≤ |x| ≤ σr₂}` come within the around cost of the cell
metric (`λ = 1`). -/
theorem exists_apply_le_aroundRaw_cell {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (k : ℤ) {V : Set (Rd d)}
    (hV : IsOpen V) {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) (hAV : annCl 0 r₁ r₂ ⊆ V) {Q P : C(unitInterval, Rd d)}
    (hQ : Q ∈ CrossPath 0 (cellScale Θ k * r₁) (cellScale Θ k * r₂))
    (hP : P ∈ CrossPath 0 (cellScale Θ k * r₁) (cellScale Θ k * r₂)) :
    ∃ s t : unitInterval, ENNReal.ofReal (D.1 (Q s, P t)) ≤
      aroundRaw ((cellMetric D Θ k 0).internal V) 0 r₁ r₂ := by
  have hσ := cellScale_pos Θ k
  obtain ⟨s, t, hst⟩ := exists_le_aroundRaw (isLength_cellMetric hL Θ k 0) hV h12 hAV (crossPath_smul hσ hQ)
    (crossPath_smul hσ hP)
  refine ⟨s, t, le_trans ?_ hst⟩
  refine le_of_eq_of_le ?_ ((cellMetric D Θ k 0).ofReal_le_internal V _ _)
  rw [cellMetric_apply, Real.exp_zero, one_mul]
  simp only [ContinuousMap.coe_mk, smul_inv_smul₀ hσ.ne']

/-- The continuous extension `P ∘ projIcc` of a curve on `[0, 1]`. -/
def extCurve (P : ℝ → Rd d) : ℝ → Rd d := fun t => P (Set.projIcc 0 1 zero_le_one t)

theorem continuous_extCurve {P : ℝ → Rd d} (hP : ContinuousOn P (Icc 0 1)) : Continuous (extCurve P) :=
  hP.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t => (Set.projIcc 0 1 zero_le_one t).2

theorem extCurve_of_mem {P : ℝ → Rd d} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : extCurve P t = P t := by
  simp [extCurve, Set.projIcc_of_mem _ ht]

/-- **SH3's shell chain.** The physical shell paths with `Λ_j` and `U_j` form a shell chain. -/
theorem isShellChain_physPath (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) :
    Hull.IsShellChain D 0 (physR Θ) (physPath D Θ) (physLam D Θ) (physU D Θ) := by
  have hP := fun j => isPhysPath_physPath hd hL Θ j
  refine ⟨fun j => (hP j).1, fun j => ?_, fun j => ?_, fun j t ht => ?_, fun j t ht t' ht' => ?_, fun j Q hQ => ?_⟩
  · rw [sub_zero, (hP j).2.1]
  · rw [sub_zero, (hP j).2.2.1]
  · rw [sub_zero]; exact ((hP j).2.2.2.1 t ht).2
  · -- diameter
    have hlen : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
        ENNReal.ofReal (D.1 (physPath D Θ j a, physPath D Θ j b)) < 2 * physCross D Θ j := fun a b ha hab hb =>
      ((D.ofReal_le_len _ hab).trans (D.len_mono _ ha hb)).trans_lt (hP j).2.2.2.2
    have hfin : 2 * physCross D Θ j ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (physCross_lt_top hd hL Θ j).ne
    have key : ENNReal.ofReal (D.1 (physPath D Θ j t, physPath D Θ j t')) < 2 * physCross D Θ j := by
      rcases le_total t t' with h | h
      · exact hlen t t' ht.1 h ht'.2
      · rw [D.apply_comm]; exact hlen t' t ht'.1 h ht.2
    have := (ENNReal.ofReal_le_iff_le_toReal hfin).1 key.le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
  · -- connection
    set σ := cellScale Θ (j - 2)
    have hr2 : physR Θ j = σ * shellR 2 := by rw [cellScale_mul_shellR]; congr 1; ring
    have hr3 : physR Θ (j + 1) = σ * shellR 3 := by rw [cellScale_mul_shellR]; congr 1; ring
    have hQc : crossOfShell hQ ∈ CrossPath 0 (σ * shellR 2) (σ * shellR 3) := by
      rw [← hr2, ← hr3]; exact crossOfShell_mem hQ
    have hπ := continuous_extCurve (hP j).1
    obtain ⟨Pc, hPc, hPcπ⟩ := exists_crossPath_of_curve hπ zero_le_one
      (c := 0) (r₁ := physR Θ j) (r₂ := physR Θ (j + 1)) (physR_lt Θ (by omega))
      (by rw [sub_zero, extCurve_of_mem ⟨le_rfl, zero_le_one⟩, (hP j).2.1])
      (by rw [sub_zero, extCurve_of_mem ⟨zero_le_one, le_rfl⟩, (hP j).2.2.1]; exact (physR_lt Θ (by omega)).le)
    have hPc' : Pc ∈ CrossPath 0 (σ * shellR 2) (σ * shellR 3) := by rw [← hr2, ← hr3]; exact hPc
    have h23 := shellR_lt (show (2 : ℤ) < 3 by norm_num)
    obtain ⟨s, t, hst⟩ := exists_apply_le_aroundRaw_cell hL Θ (j - 2) isOpen_annC2 h23.le
      (annCl_subset_ann (by linarith [shellR_pos 2]) (by linarith [shellR_pos 3])) hQc hPc'
    obtain ⟨t', ht', hPct⟩ := hPcπ t
    refine ⟨s, s.2, t', ht', ?_⟩
    have hfin := physAround_lt_top hd hL Θ j
    have e : ENNReal.ofReal (D.1 (Q s, physPath D Θ j t')) ≤ physAround D Θ j := by
      have : (crossOfShell hQ) s = Q s := rfl
      rw [← this, ← extCurve_of_mem (P := physPath D Θ j) ht', ← hPct]
      exact hst
    exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 e

/-! ### ENNReal algebra -/

theorem inv_le_inv_mul_mul {a b c : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (hb0 : b ≠ 0) (hbt : b ≠ ⊤) (hbc : b ≤ c) :
    a⁻¹ ≤ (a * b)⁻¹ * c := by
  rw [ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]
  calc a⁻¹ = a⁻¹ * b⁻¹ * b := by rw [mul_assoc, ENNReal.inv_mul_cancel hb0 hbt, mul_one]
    _ ≤ a⁻¹ * b⁻¹ * c := mul_le_mul_right hbc _

theorem ofReal_exp_neg (ℓ : ℝ) : ENNReal.ofReal (Real.exp (-ℓ)) = (ENNReal.ofReal (Real.exp ℓ))⁻¹ := by
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos ℓ)]

theorem ofReal_exp_ne_zero (ℓ : ℝ) : ENNReal.ofReal (Real.exp ℓ) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos ℓ)).ne'

theorem ofReal_exp_neg_mul_ofReal_exp (ℓ : ℝ) :
    ENNReal.ofReal (Real.exp (-ℓ)) * ENNReal.ofReal (Real.exp ℓ) = 1 := by
  rw [ofReal_exp_neg, ENNReal.inv_mul_cancel (ofReal_exp_ne_zero ℓ) ENNReal.ofReal_ne_top]

/-! ### (M3)(a): crossing lower bound -/

/-- The crossing cost through `sphInf` is below the crossing distance `Cross_D(c; r₁, r₂)`. -/
theorem sphInf_le_ofReal_cross (hd : 0 < d) {D : ContMetric d} (hL : D.IsLength) {V : Set (Rd d)} (hV : IsOpen V)
    {c : Rd d} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (hAV : annCl c r₁ r₂ ⊆ V) :
    sphInf (D.internal V) c r₁ r₂ ≤ ENNReal.ofReal (Hull.cross D c r₁ r₂) := by
  have := Hull.nontrivial_rd hd
  obtain ⟨x, hx⟩ := exists_norm_eq (Rd d) (hr₁.trans h12).le
  have hq : r₂ ≤ ‖(c + x) - c‖ := by rw [add_sub_cancel_left, hx]
  have hpq := sphInf_le_apply hL hV hr₁ h12 hAV (p := c) (q := c + x) (by rw [sub_self, norm_zero]; exact hr₁.le) hq
  have hfin : sphInf (D.internal V) c r₁ r₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpq
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal (le_csInf ⟨_, c, c + x, by rw [sub_self, norm_zero]; exact hr₁.le, hq, rfl⟩ ?_)
  rintro _ ⟨p, q, hp, hq', rfl⟩
  exact (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 (sphInf_le_apply hL hV hr₁ h12 hAV hp hq') |>.trans
    (ENNReal.toReal_ofReal (D.nonneg p q)).le

/-- The crossing domain of the cell `k`. -/
theorem smul_annA (Θ : ℝ) (k : ℤ) :
    cellScale Θ k • annA d = ann 0 (physR Θ (k - 1) / 2) (2 * physR Θ k) := by
  rw [annA, smul_ann (cellScale_pos Θ k), smul_zero, mul_div_assoc', cellScale_mul_shellR, mul_left_comm,
    cellScale_mul_shellR, add_zero]
  rfl

/-- **(M3)(a).** `e^{−ℓ} ≤ M · Cross_D(0; s_{k−1}, s_k)` for the cell mark `M` with normalization `e^ℓ`. -/
theorem ofReal_exp_neg_le_cellMark_mul_cross (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (k : ℤ)
    (ℓ : ℝ) :
    ENNReal.ofReal (Real.exp (-ℓ)) ≤
      cellMark D Θ k ℓ * ENNReal.ofReal (Hull.cross D 0 (physR Θ (k - 1)) (physR Θ k)) := by
  set sP := sphInf (D.internal (cellScale Θ k • annA d)) 0 (physR Θ (k - 1)) (physR Θ k)
  have hs : sphInf ((cellMetric D Θ k ℓ).internal (annA d)) 0 (shellR (-1)) (shellR 0) =
      ENNReal.ofReal (Real.exp ℓ) * sP := by
    rw [cellMetric, sphInf_normMetric, cellScale_mul_shellR, cellScale_mul_shellR, add_zero]
    rfl
  have hk1 : physR Θ (k - 1) < physR Θ k := physR_lt Θ (by omega)
  have hsP0 : sP ≠ 0 := (sphInf_internal_pos (by omega) D _ 0 (physR_pos Θ _).le hk1).ne'
  have hsPc : sP ≤ ENNReal.ofReal (Hull.cross D 0 (physR Θ (k - 1)) (physR Θ k)) := by
    refine sphInf_le_ofReal_cross (by omega) hL ?_ (physR_pos Θ _) hk1 ?_
    · rw [smul_annA]; exact isOpen_ann _ _ _
    · rw [smul_annA]; exact annCl_subset_ann (by linarith [physR_pos Θ (k - 1)]) (by linarith [physR_pos Θ k])
  have hsPt : sP ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsPc
  have hM : (sphInf ((cellMetric D Θ k ℓ).internal (annA d)) 0 (shellR (-1)) (shellR 0))⁻¹ ≤ cellMark D Θ k ℓ :=
    (le_max_left _ _).trans (le_max_right _ _)
  rw [ofReal_exp_neg]
  calc (ENNReal.ofReal (Real.exp ℓ))⁻¹ ≤ (ENNReal.ofReal (Real.exp ℓ) * sP)⁻¹ *
        ENNReal.ofReal (Hull.cross D 0 (physR Θ (k - 1)) (physR Θ k)) :=
        inv_le_inv_mul_mul (ofReal_exp_ne_zero ℓ) ENNReal.ofReal_ne_top hsP0 hsPt hsPc
    _ ≤ _ := by rw [← hs]; exact mul_le_mul_left hM _

/-! ### (M3)(b): crossing and connection costs -/

/-- **(M3)(b).** `Λ_{k+2} + 2U_{k+2} ≤ e^{−ℓ} M`. -/
theorem ofReal_physLam_add_le (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (k : ℤ) (ℓ : ℝ) :
    ENNReal.ofReal (physLam D Θ (k + 2) + 2 * physU D Θ (k + 2)) ≤
      ENNReal.ofReal (Real.exp (-ℓ)) * cellMark D Θ k ℓ := by
  have hc := physCross_lt_top hd hL Θ (k + 2)
  have ha := physAround_lt_top hd hL Θ (k + 2)
  have hT : 2 * sphInf ((cellMetric D Θ k ℓ).internal (annB2 d)) 0 (shellR 2) (shellR 4) +
      2 * aroundRaw ((cellMetric D Θ k ℓ).internal (annC2 d)) 0 (shellR 2) (shellR 3) ≤ cellMark D Θ k ℓ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [sphInf_cellMetric_B2, aroundRaw_cellMetric_C2] at hT
  have e : ENNReal.ofReal (physLam D Θ (k + 2) + 2 * physU D Θ (k + 2)) =
      2 * physCross D Θ (k + 2) + 2 * physAround D Θ (k + 2) := by
    rw [physLam, physU, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hc.ne, ENNReal.ofReal_toReal ha.ne]
    norm_num
  rw [e]
  calc 2 * physCross D Θ (k + 2) + 2 * physAround D Θ (k + 2)
      = ENNReal.ofReal (Real.exp (-ℓ)) * (ENNReal.ofReal (Real.exp ℓ) *
          (2 * physCross D Θ (k + 2) + 2 * physAround D Θ (k + 2))) := by
        rw [← mul_assoc, ofReal_exp_neg_mul_ofReal_exp, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-ℓ)) * cellMark D Θ k ℓ := by
        refine mul_le_mul_right ?_ _
        calc ENNReal.ofReal (Real.exp ℓ) * (2 * physCross D Θ (k + 2) + 2 * physAround D Θ (k + 2))
            = 2 * (ENNReal.ofReal (Real.exp ℓ) * physCross D Θ (k + 2)) +
                2 * (ENNReal.ofReal (Real.exp ℓ) * physAround D Θ (k + 2)) := by ring
          _ ≤ _ := hT

/-! ### Connectors and the thin-band sets -/

/-- The defining properties of the connector from `P_k` to `P_{k+1}`. -/
def IsConnector (D : ContMetric d) (Θ : ℝ) (k : ℤ) (π : ℝ → Rd d) : Prop :=
  ContinuousOn π (Icc 0 1) ∧ (∃ s ∈ Icc (0 : ℝ) 1, π 0 = physPath D Θ k s) ∧
    (∃ t ∈ Icc (0 : ℝ) 1, π 1 = physPath D Θ (k + 1) t) ∧ (∀ u ∈ Icc (0 : ℝ) 1, π u ∈ physWC Θ (k + 1)) ∧
    D.len π 0 1 ≤ 2 * connCost D Θ k

open Classical in
/-- **The connector** from `P_k` to `P_{k+1}` (a choice; junk if none exists). -/
def physConn (D : ContMetric d) (Θ : ℝ) (k : ℤ) : ℝ → Rd d :=
  if h : ∃ π, IsConnector D Θ k π then h.choose else fun _ => 0

theorem exists_isConnector (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (k : ℤ) :
    ∃ π, IsConnector D Θ k π := by
  have hP := fun j => isPhysPath_physPath hd hL Θ j
  set σ := cellScale Θ k
  have hr1 : physR Θ (k + 1) = σ * shellR 1 := (cellScale_mul_shellR Θ k 1).symm
  have hr2 : physR Θ (k + 2) = σ * shellR 2 := (cellScale_mul_shellR Θ k 2).symm
  have hlt12 : physR Θ (k + 1) < physR Θ (k + 2) := physR_lt Θ (by omega)
  -- the two crossings of shell `k + 1`
  obtain ⟨Q₁, hQ₁, hQ₁π⟩ := exists_crossPath_of_curve (continuous_extCurve (hP k).1) zero_le_one
    (c := 0) (r₁ := physR Θ (k + 1)) (r₂ := physR Θ (k + 2)) hlt12
    (by rw [sub_zero, extCurve_of_mem ⟨le_rfl, zero_le_one⟩, (hP k).2.1]; exact (physR_lt Θ (by omega)).le)
    (by rw [sub_zero, extCurve_of_mem ⟨zero_le_one, le_rfl⟩, (hP k).2.2.1])
  obtain ⟨Q₂, hQ₂, hQ₂π⟩ := exists_crossPath_of_curve (continuous_extCurve (hP (k + 1)).1) zero_le_one
    (c := 0) (r₁ := physR Θ (k + 1)) (r₂ := physR Θ (k + 2)) hlt12
    (by rw [sub_zero, extCurve_of_mem ⟨le_rfl, zero_le_one⟩, (hP (k + 1)).2.1])
    (by rw [sub_zero, extCurve_of_mem ⟨zero_le_one, le_rfl⟩, (hP (k + 1)).2.2.1, add_assoc]
        exact (physR_lt Θ (by omega)).le)
  have hQ₁' : Q₁ ∈ CrossPath 0 (σ * shellR 1) (σ * shellR 2) := by rw [← hr1, ← hr2]; exact hQ₁
  have hQ₂' : Q₂ ∈ CrossPath 0 (σ * shellR 1) (σ * shellR 2) := by rw [← hr1, ← hr2]; exact hQ₂
  have hσ := cellScale_pos Θ k
  have h12 := shellR_lt (show (1 : ℤ) < 2 by norm_num)
  obtain ⟨s, t, hst⟩ := exists_le_aroundRaw (isLength_cellMetric hL Θ k 0) isOpen_annC1 h12.le
    (annCl_subset_ann (by linarith [shellR_pos 1]) (by linarith [shellR_pos 2])) (crossPath_smul hσ hQ₁')
    (crossPath_smul hσ hQ₂')
  -- the physical internal distance
  have hint : D.internal (physWC Θ (k + 1)) (Q₁ s) (Q₂ t) ≤ connCost D Θ k := by
    refine le_of_eq_of_le ?_ hst
    rw [internal_cellMetric, Real.exp_zero, ENNReal.ofReal_one, one_mul, cellMetric, internal_normMetric,
      Real.exp_zero, ENNReal.ofReal_one, one_mul, smul_annC1]
    simp only [ContinuousMap.coe_mk, smul_inv_smul₀ hσ.ne']
  obtain ⟨s', hs', hs's⟩ := hQ₁π s
  obtain ⟨t', ht', ht't⟩ := hQ₂π t
  rw [extCurve_of_mem hs'] at hs's
  rw [extCurve_of_mem ht'] at ht't
  have e2 : physR Θ (k + 1 + 1) = physR Θ (k + 2) := by congr 1; ring
  have hmemW : ∀ x ∈ annCl (0 : Rd d) (physR Θ (k + 1)) (physR Θ (k + 2)), x ∈ physWC Θ (k + 1) := by
    intro x hx
    rw [physWC, e2]
    exact annCl_subset_ann (by linarith [physR_pos Θ (k + 1)]) (by linarith [physR_pos Θ (k + 2)]) hx
  by_cases h0 : connCost D Θ k = 0
  · -- the two points coincide
    have hD0 : D.1 (Q₁ s, Q₂ t) = 0 := by
      have h := (D.ofReal_le_internal _ _ _).trans (hint.trans h0.le)
      exact le_antisymm (ENNReal.ofReal_eq_zero.1 (le_antisymm h bot_le)) (D.nonneg _ _)
    have heq : Q₁ s = Q₂ t := D.eq_of_apply_eq_zero hD0
    refine ⟨fun _ => Q₁ s, continuousOn_const, ⟨s', hs', hs's⟩, ⟨t', ht', heq.trans ht't⟩,
      fun _ _ => hmemW _ (CrossPath.mem_annCl hlt12.le hQ₁ s), ?_⟩
    rw [ContMetric.len_def, curveLength, eVariationOn.constant_on]
    · exact zero_le
    · refine Set.Subsingleton.anti (Set.subsingleton_singleton (a := D.pt (Q₁ s))) ?_
      rintro _ ⟨_, _, rfl⟩
      rfl
  · have hfin := connCost_lt_top hd hL Θ k
    have hlt : D.internal (physWC Θ (k + 1)) (Q₁ s) (Q₂ t) < 2 * connCost D Θ k := by
      refine hint.trans_lt ?_
      rw [two_mul]; exact ENNReal.lt_add_right hfin.ne h0
    obtain ⟨π, hπc, hπ0, hπ1, hπW, hπl⟩ := exists_curve_of_internal_lt hlt
    exact ⟨π, hπc.continuousOn, ⟨s', hs', hπ0.trans hs's⟩, ⟨t', ht', hπ1.trans ht't⟩, hπW, hπl.le⟩

theorem isConnector_physConn (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (k : ℤ) :
    IsConnector D Θ k (physConn D Θ k) := by
  have h := exists_isConnector hd hL Θ k
  rw [physConn, dite_eq_left h]
  exact h.choose_spec

/-- **The thin-band set** `P'_k = P_k ∪ connector_k` (blueprint A SH6/SH7). -/
def thinSet (D : ContMetric d) (Θ : ℝ) (k : ℤ) : Set (Rd d) :=
  physPath D Θ k '' Icc 0 1 ∪ physConn D Θ k '' Icc 0 1

/-! ### Structure of the thin-band sets -/

theorem thinSet_subset (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (k : ℤ) :
    thinSet D Θ k ⊆ annCl 0 (physR Θ k / 2) (2 * physR Θ (k + 2)) := by
  have hP := isPhysPath_physPath hd hL Θ k
  have hC := isConnector_physConn hd hL Θ k
  have h2 := physR_pos Θ (k + 2)
  rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
  · obtain ⟨hW, hn⟩ := hP.2.2.2.1 t ht
    rw [physWB, ann, mem_ofPred_eq, sub_zero] at hW
    exact ⟨by rw [sub_zero]; exact hW.1.le, by rw [sub_zero]; linarith⟩
  · have hW := hC.2.2.2.1 t ht
    rw [physWC, ann, mem_ofPred_eq, sub_zero, show physR Θ (k + 1 + 1) = physR Θ (k + 2) by congr 1; ring] at hW
    have h01 := physR_lt Θ (show k < k + 1 by omega)
    exact ⟨by rw [sub_zero]; linarith [hW.1], by rw [sub_zero]; exact hW.2.le⟩

theorem isPreconnected_thinSet (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (k : ℤ) :
    IsPreconnected (thinSet D Θ k) := by
  have hP := isPhysPath_physPath hd hL Θ k
  have hC := isConnector_physConn hd hL Θ k
  obtain ⟨s₀, hs₀, h0⟩ := hC.2.1
  refine IsPreconnected.union (physConn D Θ k 0) ⟨s₀, hs₀, h0.symm⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    (isPreconnected_Icc.image _ hP.1) (isPreconnected_Icc.image _ hC.1)

theorem thinSet_inter_succ_nonempty (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (k : ℤ) :
    (thinSet D Θ k ∩ thinSet D Θ (k + 1)).Nonempty := by
  have hC := isConnector_physConn hd hL Θ k
  obtain ⟨t₀, ht₀, h1⟩ := hC.2.2.1
  exact ⟨physConn D Θ k 1, Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, Or.inl ⟨t₀, ht₀, h1.symm⟩⟩

/-! ### (M3)(c): diameters of the thin-band sets -/

theorem ofReal_apply_le_len_of_mem (D : ContMetric d) {P : ℝ → Rd d} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : ENNReal.ofReal (D.1 (P a, P b)) ≤ D.len P 0 1 := by
  rcases le_total a b with h | h
  · exact (D.ofReal_le_len P h).trans (D.len_mono P ha.1 hb.2)
  · rw [D.apply_comm]; exact (D.ofReal_le_len P h).trans (D.len_mono P hb.1 ha.2)

/-- **(M3)(c).** The diameter of the thin-band set `P'_k` is at most `e^{−ℓ} M`. -/
theorem ofReal_apply_le_of_mem_thinSet (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ) (k : ℤ)
    (ℓ : ℝ) {x y : Rd d} (hx : x ∈ thinSet D Θ k) (hy : y ∈ thinSet D Θ k) :
    ENNReal.ofReal (D.1 (x, y)) ≤ ENNReal.ofReal (Real.exp (-ℓ)) * cellMark D Θ k ℓ := by
  have hP := isPhysPath_physPath hd hL Θ k
  have hC := isConnector_physConn hd hL Θ k
  obtain ⟨s₀, hs₀, h0⟩ := hC.2.1
  set LP := D.len (physPath D Θ k) 0 1
  set LC := D.len (physConn D Θ k) 0 1
  have hsum : ENNReal.ofReal (D.1 (x, y)) ≤ LP + LC := by
    have key : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
        ENNReal.ofReal (D.1 (physPath D Θ k a, physConn D Θ k b)) ≤ LP + LC := by
      intro a b ha hb
      calc ENNReal.ofReal (D.1 (physPath D Θ k a, physConn D Θ k b))
          ≤ ENNReal.ofReal (D.1 (physPath D Θ k a, physPath D Θ k s₀) + D.1 (physConn D Θ k 0,
              physConn D Θ k b)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← h0]; exact D.apply_triangle _ _ _
        _ ≤ ENNReal.ofReal (D.1 (physPath D Θ k a, physPath D Θ k s₀)) +
              ENNReal.ofReal (D.1 (physConn D Θ k 0, physConn D Θ k b)) := ENNReal.ofReal_add_le
        _ ≤ LP + LC := add_le_add (ofReal_apply_le_len_of_mem D ha hs₀)
              (ofReal_apply_le_len_of_mem D ⟨le_rfl, zero_le_one⟩ hb)
    rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact (ofReal_apply_le_len_of_mem D ha hb).trans le_self_add
    · exact key ha hb
    · rw [D.apply_comm]; exact key hb ha
    · exact (ofReal_apply_le_len_of_mem D ha hb).trans le_add_self
  have hT : 2 * sphInf ((cellMetric D Θ k ℓ).internal (annB1 d)) 0 (shellR 0) (shellR 2) +
      2 * aroundRaw ((cellMetric D Θ k ℓ).internal (annC1 d)) 0 (shellR 1) (shellR 2) ≤ cellMark D Θ k ℓ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  rw [sphInf_cellMetric_B1, aroundRaw_cellMetric_C1] at hT
  calc ENNReal.ofReal (D.1 (x, y)) ≤ LP + LC := hsum
    _ ≤ 2 * physCross D Θ k + 2 * connCost D Θ k := add_le_add hP.2.2.2.2.le hC.2.2.2.2
    _ = ENNReal.ofReal (Real.exp (-ℓ)) * (2 * (ENNReal.ofReal (Real.exp ℓ) * physCross D Θ k) +
          2 * (ENNReal.ofReal (Real.exp ℓ) * connCost D Θ k)) := by
        rw [show 2 * (ENNReal.ofReal (Real.exp ℓ) * physCross D Θ k) + 2 * (ENNReal.ofReal (Real.exp ℓ) *
          connCost D Θ k) = ENNReal.ofReal (Real.exp ℓ) * (2 * physCross D Θ k + 2 * connCost D Θ k) by ring,
          ← mul_assoc, ofReal_exp_neg_mul_ofReal_exp, one_mul]
    _ ≤ _ := mul_le_mul_right hT _

/-! ### (M3)(d): lower marks -/

/-- **(M3)(d), core.** `e^{−ℓ} ≤ M · Low_D({s_k/2 ≤ |x| ≤ 2s_{k+2}})`. -/
theorem ofReal_exp_neg_le_cellMark_mul_lowMark (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) (Θ : ℝ)
    (k : ℤ) (ℓ : ℝ) :
    ENNReal.ofReal (Real.exp (-ℓ)) ≤
      cellMark D Θ k ℓ * ENNReal.ofReal (Hull.lowMark D 0 (physR Θ k / 2) (2 * physR Θ (k + 2))) := by
  set σ := cellScale Θ k
  have hσ := cellScale_pos Θ k
  set a := physR Θ k / 2 with ha_def
  have ha : 0 < a := by have := physR_pos Θ k; positivity
  have haσ : σ * markA = a := cellScale_mul_markA Θ k
  have hb : markBeta * a = 2 * physR Θ (k + 2) := by
    rw [← haσ, mul_left_comm, markBeta_mul_markA, mul_left_comm, cellScale_mul_shellR]
  have hab : a ≤ 2 * physR Θ (k + 2) := by
    have := physR_lt Θ (show k < k + 2 by omega); linarith
  -- the cover
  set cs : Finset (Rd d) := (coverF d).image fun f => a • f
  have hcover : ∀ z : Rd d, a ≤ ‖z - 0‖ → ‖z - 0‖ ≤ 2 * physR Θ (k + 2) → ∃ ci ∈ cs, ‖z - ci‖ ≤ 1 / 4 * a := by
    intro z hz1 hz2
    obtain ⟨f, hf, hzf⟩ := coverF_spec ha 0 z hz1 (hb ▸ hz2)
    exact ⟨a • f, Finset.mem_image_of_mem _ hf, by rwa [zero_add] at hzf⟩
  have hcs : cs.Nonempty := by
    have := Hull.nontrivial_rd (show 0 < d by omega)
    obtain ⟨z, hz⟩ := exists_norm_eq (Rd d) ha.le
    obtain ⟨ci, hci, -⟩ := hcover z (by rw [sub_zero, hz]) (by rw [sub_zero, hz]; exact hab)
    exact ⟨ci, hci⟩
  have hlow := Hull.inf'_cross_le_lowMark (D := D) (by omega) ha hab (by norm_num) hcs hcover
  obtain ⟨ci, hci, heq⟩ := Finset.exists_mem_eq_inf' hcs (fun ci => Hull.cross D ci (1 / 4 * a) (a / 2))
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hci
  refine le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_le_ofReal (heq ▸ hlow)) _)
  -- the lower-mark term of the cell mark
  set sP := sphInf (D.internal (σ • annE f)) (a • f) (1 / 4 * a) (a / 2)
  have hs : sphInf ((cellMetric D Θ k ℓ).internal (annE f)) (markA • f) (markA / 4) (markA / 2) =
      ENNReal.ofReal (Real.exp ℓ) * sP := by
    rw [cellMetric, sphInf_normMetric_center, smul_smul, haσ]
    congr 2
    · rw [← haσ]; ring
    · rw [← haσ]; ring
  have hV : σ • annE f = ann (a • f) (a / 8) (5 * a / 8) := by
    rw [annE, smul_ann hσ, smul_smul, haσ, ← haσ]
    congr 1 <;> ring
  have hsP0 : sP ≠ 0 := (sphInf_internal_pos (by omega) D _ _ (by positivity) (by linarith)).ne'
  have hsPc : sP ≤ ENNReal.ofReal (Hull.cross D (a • f) (1 / 4 * a) (a / 2)) := by
    refine sphInf_le_ofReal_cross (by omega) hL ?_ (by positivity) (by linarith) ?_
    · rw [hV]; exact isOpen_ann _ _ _
    · rw [hV]; exact annCl_subset_ann (by linarith) (by linarith)
  have hsPt : sP ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsPc
  have hM : (sphInf ((cellMetric D Θ k ℓ).internal (annE f)) (markA • f) (markA / 4) (markA / 2))⁻¹ ≤
      cellMark D Θ k ℓ :=
    (le_iSup (fun f : coverF d => (sphInf ((cellMetric D Θ k ℓ).internal (annE f.1)) (markA • f.1) (markA / 4)
      (markA / 2))⁻¹) ⟨f, hf⟩).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  rw [ofReal_exp_neg]
  calc (ENNReal.ofReal (Real.exp ℓ))⁻¹ ≤ (ENNReal.ofReal (Real.exp ℓ) * sP)⁻¹ *
        ENNReal.ofReal (Hull.cross D (a • f) (1 / 4 * a) (a / 2)) :=
        inv_le_inv_mul_mul (ofReal_exp_ne_zero ℓ) ENNReal.ofReal_ne_top hsP0 hsPt hsPc
    _ ≤ _ := by rw [← hs]; exact mul_le_mul_left hM _

/-- **(M3)(d).** If the thin-band set `P'_k` meets the hull sphere `Σ_v(0)` (`v > 0`), then
`e^{−ℓ} ≤ M · diam_D Σ_v(0)`. -/
theorem ofReal_exp_neg_le_cellMark_mul_dDiam (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength)
    [ProperSpace D.Space] (Θ : ℝ) (k : ℤ) (ℓ : ℝ) {v : ℝ} (hv : 0 < v)
    (hne : (thinSet D Θ k ∩ Hull.hullSphere D 0 v).Nonempty) :
    ENNReal.ofReal (Real.exp (-ℓ)) ≤ cellMark D Θ k ℓ * ENNReal.ofReal (Hull.dDiam D (Hull.hullSphere D 0 v)) := by
  have hsub := thinSet_subset hd hL Θ k
  have hlow := Hull.le_dDiam_hullSphere_of_subset_shell hL (c := 0) (K := thinSet D Θ k)
    (a := physR Θ k / 2) (b := 2 * physR Θ (k + 2)) (by have := physR_pos Θ k; positivity)
    (fun x hx => hsub hx) le_rfl hv hne
  exact (ofReal_exp_neg_le_cellMark_mul_lowMark hd hL Θ k ℓ).trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal hlow) _)

end ConformalDimension.Marks
