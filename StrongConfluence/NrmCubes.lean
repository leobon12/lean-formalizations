import NonposCharge.Proofs.S08OccGeo

/-!
# Shared definitions, part 1: cubes and shells of the maximum norm, and their copies `z + r·`

| notion | Lean |
|---|---|
| `|x - z|` (maximum norm) | `supD z x` (`NonposCharge.Proofs.supD`) |
| `B_r(z)`, closed cube, `∂B_r(z)` | `obox z r`, `cbox z r` (`HigherDimLFPP.DGZ`), `lsph z r` (`HigherDimLQGMetric.DGZ`) |
| `z + r A(a,b)`, `A(a,b) = B_b(0) \ closed B_a(0)` | `shl z r a b`; `A(a,b) = shl 0 1 a b` |
| the closed shell `{ra ≤ |x - z| ≤ rb}` | `cshl z r a b` |
| the coordinates `z + r·` | the map `x ↦ z + r • x`; lemmas `*_sim` (membership), `image_shl`, `preimage_shl` |

`Space d` carries the Euclidean norm; `cbox_subset_closedBall`, `closedBall_subset_cbox` compare. (The names are `shl`, `cshl` because the libraries have other sets called `shell`.)
-/

set_option autoImplicit false
noncomputable section
open Set Metric Topology
open PositiveQMetric NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)

namespace StrongConfluence.Nrm

variable {d : ℕ} {z w x : Space d} {r s a b a' b' : ℝ}

/-- `z + r A(a,b)`, open -/
def shl (z : Space d) (r a b : ℝ) : Set (Space d) := obox z (r * b) \ cbox z (r * a)

/-- `{ra ≤ |x - z| ≤ rb}` -/
def cshl (z : Space d) (r a b : ℝ) : Set (Space d) := cbox z (r * b) \ obox z (r * a)

theorem mem_shl (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 < b) : x ∈ shl z r a b ↔ r * a < supD z x ∧ supD z x < r * b := by
  rw [shl, mem_sdiff, ← supD_lt_iff (mul_pos hr hb), ← supD_le_iff (mul_nonneg hr.le ha), not_le, and_comm]

theorem mem_cshl (hr : 0 < r) (ha : 0 < a) (hb : 0 ≤ b) : x ∈ cshl z r a b ↔ r * a ≤ supD z x ∧ supD z x ≤ r * b := by
  rw [cshl, mem_sdiff, ← supD_lt_iff (mul_pos hr ha), ← supD_le_iff (mul_nonneg hr.le hb), not_lt, and_comm]

theorem mem_lsph (hr : 0 < r) : x ∈ lsph z r ↔ supD z x = r := by
  rw [lsph, mem_sdiff, ← supD_lt_iff hr, ← supD_le_iff hr.le, not_lt, le_antisymm_iff]

/-! ### Topology -/

theorem isOpen_obox (z : Space d) (r : ℝ) : IsOpen (obox z r) := by
  have h : obox z r = ⋂ i, {x : Space d | |x i - z i| < r} := by ext x; simp [obox]
  rw [h]; exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

theorem isCompact_cbox (z : Space d) (r : ℝ) : IsCompact (cbox z r) := HigherDimLFPP.Osc.isCompact_box z r
theorem isClosed_cbox (z : Space d) (r : ℝ) : IsClosed (cbox z r) := (isCompact_cbox z r).isClosed
theorem isOpen_shl (z : Space d) (r a b : ℝ) : IsOpen (shl z r a b) := (isOpen_obox z _).sdiff (isClosed_cbox z _)
theorem isCompact_cshl (z : Space d) (r a b : ℝ) : IsCompact (cshl z r a b) := (isCompact_cbox z _).diff (isOpen_obox z _)
theorem isClosed_cshl (z : Space d) (r a b : ℝ) : IsClosed (cshl z r a b) := (isCompact_cshl z r a b).isClosed

theorem obox_subset_cbox (z : Space d) (r : ℝ) : obox z r ⊆ cbox z r := fun _ h i => (h i).le
theorem obox_mono (z : Space d) (h : r ≤ s) : obox z r ⊆ obox z s := fun _ hx i => (hx i).trans_le h
theorem cbox_mono (z : Space d) (h : r ≤ s) : cbox z r ⊆ cbox z s := fun _ hx i => (hx i).trans h
theorem cbox_subset_obox (z : Space d) (h : r < s) : cbox z r ⊆ obox z s := fun _ hx i => (hx i).trans_lt h

theorem shl_subset_cshl (z : Space d) (r a b : ℝ) : shl z r a b ⊆ cshl z r a b := sdiff_subset_sdiff (obox_subset_cbox z _) (obox_subset_cbox z _)
theorem shl_mono (z : Space d) (hr : 0 ≤ r) (ha : a' ≤ a) (hb : b ≤ b') : shl z r a b ⊆ shl z r a' b' :=
  sdiff_subset_sdiff (obox_mono z (mul_le_mul_of_nonneg_left hb hr)) (cbox_mono z (mul_le_mul_of_nonneg_left ha hr))
theorem cshl_mono (z : Space d) (hr : 0 ≤ r) (ha : a' ≤ a) (hb : b ≤ b') : cshl z r a b ⊆ cshl z r a' b' :=
  sdiff_subset_sdiff (cbox_mono z (mul_le_mul_of_nonneg_left hb hr)) (obox_mono z (mul_le_mul_of_nonneg_left ha hr))
/-- a closed shell in a larger open one -/
theorem cshl_subset_shl (z : Space d) (hr : 0 < r) (ha : a' < a) (hb : b < b') : cshl z r a b ⊆ shl z r a' b' :=
  sdiff_subset_sdiff (cbox_subset_obox z (mul_lt_mul_of_pos_left hb hr)) (cbox_subset_obox z (mul_lt_mul_of_pos_left ha hr))
theorem closure_shl_subset (z : Space d) (r a b : ℝ) : closure (shl z r a b) ⊆ cshl z r a b := closure_minimal (shl_subset_cshl z r a b) (isClosed_cshl z r a b)
theorem shl_subset_obox (z : Space d) (r a b : ℝ) : shl z r a b ⊆ obox z (r * b) := sdiff_subset
theorem isBounded_shl (z : Space d) (r a b : ℝ) : Bornology.IsBounded (shl z r a b) := (isCompact_cshl z r a b).isBounded.subset (shl_subset_cshl z r a b)

/-- shells of the same center at separated scales are disjoint -/
theorem disjoint_shl (z : Space d) (h : r * b ≤ s * a) : Disjoint (shl z r a b) (shl z s a b) :=
  disjoint_left.2 fun _ h1 h2 => h2.2 (obox_subset_cbox z _ (obox_mono z h h1.1))

/-- For `d ≥ 2` the closed shell is connected. -/
theorem isConnected_cshl (hd : 2 ≤ d) (z : Space d) (hr : 0 < r) (ha : 0 < a) (hab : a ≤ b) : IsConnected (cshl z r a b) := by
  have h := (isConnected_shell_S11Fin (d := d) hd (mul_pos hr ha) (mul_le_mul_of_nonneg_left hab hr.le)).image (fun x => z + x) (by fun_prop)
  convert h using 1
  ext x
  simp only [cshl, NonposCharge.Proofs.shell, cbox, obox, mem_image, mem_sdiff, mem_ofPred_eq, PiLp.zero_apply, sub_zero]
  constructor
  · intro hx; exact ⟨x - z, by simpa using hx, by simp⟩
  · rintro ⟨y, hy, rfl⟩; simpa using hy

/-- For `d ≥ 2` the open shell is connected. -/
theorem isConnected_shl (hd : 2 ≤ d) (z : Space d) (hr : 0 < r) (ha : 0 < a) (hab : a < b) : IsConnected (shl z r a b) := by
  have hb := ha.trans hab
  have hm : a < (a + b) / 2 ∧ (a + b) / 2 < b := ⟨by linarith, by linarith⟩
  refine ⟨(isConnected_cshl hd z hr (by linarith : 0 < (a + b) / 2) le_rfl).nonempty.mono (cshl_subset_shl z hr hm.1 hm.2), ?_⟩
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  rw [mem_shl hr ha.le hb] at hx hy
  have e : ∀ t, r * (t / r) = t := fun t => mul_div_cancel₀ t hr.ne'
  have h1 : a < min (supD z x) (supD z y) / r := by rw [lt_div_iff₀ hr, mul_comm]; exact lt_min hx.1 hy.1
  have h2 : max (supD z x) (supD z y) / r < b := by rw [div_lt_iff₀ hr, mul_comm]; exact max_lt hx.2 hy.2
  have h3 : min (supD z x) (supD z y) / r ≤ max (supD z x) (supD z y) / r := div_le_div_of_nonneg_right min_le_max hr.le
  refine ⟨cshl z r _ _, cshl_subset_shl z hr h1 h2, ?_, ?_, (isConnected_cshl hd z hr (ha.trans h1) h3).isPreconnected⟩
  · rw [mem_cshl hr (ha.trans h1) ((ha.trans h1).le.trans h3), e, e]; exact ⟨min_le_left _ _, le_max_left _ _⟩
  · rw [mem_cshl hr (ha.trans h1) ((ha.trans h1).le.trans h3), e, e]; exact ⟨min_le_right _ _, le_max_right _ _⟩

/-! ### The coordinates `z + r·` -/

theorem abs_sim (hr : 0 < r) (i : Fin d) : |(z + r • x) i - (z + r • w) i| = r * |x i - w i| := by
  have h : (z + r • x) i - (z + r • w) i = r * (x i - w i) := by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [h, abs_mul, abs_of_pos hr]

theorem obox_sim (hr : 0 < r) : z + r • x ∈ obox (z + r • w) (r * s) ↔ x ∈ obox w s :=
  forall_congr' fun i => by rw [abs_sim hr, mul_lt_mul_iff_right₀ hr]
theorem cbox_sim (hr : 0 < r) : z + r • x ∈ cbox (z + r • w) (r * s) ↔ x ∈ cbox w s :=
  forall_congr' fun i => by rw [abs_sim hr, mul_le_mul_iff_right₀ hr]
theorem shl_sim (hr : 0 < r) : z + r • x ∈ shl (z + r • w) (r * s) a b ↔ x ∈ shl w s a b := by
  rw [shl, shl, mem_sdiff, mem_sdiff, mul_assoc, mul_assoc, obox_sim hr, cbox_sim hr]
theorem cshl_sim (hr : 0 < r) : z + r • x ∈ cshl (z + r • w) (r * s) a b ↔ x ∈ cshl w s a b := by
  rw [cshl, cshl, mem_sdiff, mem_sdiff, mul_assoc, mul_assoc, obox_sim hr, cbox_sim hr]

/-- `z + r x ∈ z + r A(a,b)` iff `x ∈ A(a,b)` -/
theorem shl_sim_one (hr : 0 < r) : z + r • x ∈ shl z r a b ↔ x ∈ shl 0 1 a b := by
  simpa using shl_sim (z := z) (w := 0) (x := x) (s := 1) (a := a) (b := b) hr
theorem cshl_sim_one (hr : 0 < r) : z + r • x ∈ cshl z r a b ↔ x ∈ cshl 0 1 a b := by
  simpa using cshl_sim (z := z) (w := 0) (x := x) (s := 1) (a := a) (b := b) hr

theorem sim_surj (hr : 0 < r) (z y : Space d) : z + r • (r⁻¹ • (y - z)) = y := by
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

theorem image_shl (hr : 0 < r) (z w : Space d) (s a b : ℝ) : (fun x => z + r • x) '' shl w s a b = shl (z + r • w) (r * s) a b := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact (shl_sim hr).2 hx
  · intro hy; rw [← sim_surj hr z y] at hy; exact ⟨_, (shl_sim hr).1 hy, sim_surj hr z y⟩
theorem image_cshl (hr : 0 < r) (z w : Space d) (s a b : ℝ) : (fun x => z + r • x) '' cshl w s a b = cshl (z + r • w) (r * s) a b := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact (cshl_sim hr).2 hx
  · intro hy; rw [← sim_surj hr z y] at hy; exact ⟨_, (cshl_sim hr).1 hy, sim_surj hr z y⟩
theorem preimage_shl (hr : 0 < r) (z w : Space d) (s a b : ℝ) : (fun x => z + r • x) ⁻¹' shl (z + r • w) (r * s) a b = shl w s a b := ext fun _ => shl_sim hr
theorem shl_eq_image (hr : 0 < r) (z : Space d) (a b : ℝ) : shl z r a b = (fun x => z + r • x) '' shl 0 1 a b := by
  rw [image_shl hr]; simp

/-! ### Comparison with Euclidean balls -/

theorem closedBall_subset_cbox (z : Space d) (r : ℝ) : closedBall z r ⊆ cbox z r := fun x hx i => by
  have h := (PiLp.norm_apply_le (x - z) i).trans (mem_closedBall_iff_norm.1 hx)
  simpa using h
theorem ball_subset_obox (z : Space d) (r : ℝ) : ball z r ⊆ obox z r := fun x hx i => by
  have h := (PiLp.norm_apply_le (x - z) i).trans_lt (mem_ball_iff_norm.1 hx)
  simpa using h
theorem cbox_subset_closedBall (z : Space d) (hr : 0 ≤ r) : cbox z r ⊆ closedBall z (√d * r) := fun x hx => by
  rw [mem_closedBall, EuclideanSpace.dist_eq, ← Real.sqrt_sq hr, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ (r ^ 2) fun i _ => ?_).trans (by simp))
  rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2

end StrongConfluence.Nrm
