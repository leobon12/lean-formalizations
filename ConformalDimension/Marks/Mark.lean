import ConformalDimension.Marks.Shapes

/-!
# The mark geometry and the unit mark (packet PB7, blueprint B §B6 interface)

**Geometry (cell-start coordinates).** At the start `s = k + Θ` of the physical cell `[k + Θ, k + 1 + Θ)` the shells of
blueprint A §A2.4 are placed at the radii `ρ e^{j+Θ}` (`ρ = e⁴`, `shellRho`); rescaled by `e^{-s}` the shell `k + i`
sits at `shellR i = ρ eⁱ`. The unit mark reads the metric on the following fixed open annuli (all inside
`markRegion = {ρ/20 < |x| < 3ρe⁴}`, whose inner radius `ρ/20 ≈ 2.73` exceeds `2 s_K = 2`):
* `annA = ann 0 (ρe⁻¹/2) (2ρ)` (crossing `ρe⁻¹ → ρ`: shell `k − 1`, the `L_{k−1}` of (2.4));
* `annB1 = ann 0 (ρ/2) (2ρe²)` (path `ρ → ρe²`: shell path `P_k`), `annB2 = ann 0 (ρe²/2) (2ρe⁴)` (`P_{k+2}`);
* `annC1 = ann 0 (ρe/2) (2ρe²)` (around shell `k + 1`), `annC2 = ann 0 (ρe²/2) (2ρe³)` (around shell `k + 2`);
* `annE f = ann (a f) (a/8) (5a/8)`, `a = ρ/2`, `f ∈ coverF` (the small annuli `{a/4 ≤ |x − af| ≤ a/2}` of the cover of
  the shell `{a ≤ |x| ≤ 4e² a}` used for lower marks, SH5 (ii)).

**The unit mark** `markRaw I` of a family `I V` of internal metrics: the maximum of `1`, the inverse crossing cost
`1/sphInf (I annA) 0 (ρe⁻¹) ρ`, the cost `2 sphInf (I annB2) 0 (ρe²) (ρe⁴) + 2 aroundRaw (I annC2) 0 (ρe²) (ρe³)`
(bounds `C_{k+2} = Λ_{k+2} + 2U_{k+2}`), the cost `2 sphInf (I annB1) 0 ρ (ρe²) + 2 aroundRaw (I annC1) 0 (ρe) (ρe²)`
(bounds the diameter of the thin-band set `P'_k`), and the inverse lower-mark costs `1/sphInf (I (annE f)) (af) (a/4)
(a/2)`. `markOf D := markRaw (chainInf D)` is Borel in `D` (`measurable_markOf`) and equals `markInt D :=
markRaw D.internal` for length metrics (`markOf_eq_markInt`). Weyl/scaling monotonicity (`markRaw_le_mul`): if the
internal metrics are comparable within a factor `a ≥ 1` on the mark annuli, the marks are.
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

/-! ### Constants -/

/-- `ρ = e⁴`. -/
def shellRho : ℝ := Real.exp 4

/-- The cell-start radius of the shell `k + i`: `ρ eⁱ`. -/
def shellR (i : ℤ) : ℝ := shellRho * Real.exp i

theorem shellRho_pos : 0 < shellRho := Real.exp_pos 4

theorem shellR_pos (i : ℤ) : 0 < shellR i := mul_pos shellRho_pos (Real.exp_pos _)

theorem shellR_lt {i j : ℤ} (h : i < j) : shellR i < shellR j :=
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by exact_mod_cast h)) shellRho_pos

theorem shellR_le {i j : ℤ} (h : i ≤ j) : shellR i ≤ shellR j :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by exact_mod_cast h)) shellRho_pos.le

theorem shellR_zero : shellR 0 = shellRho := by simp [shellR]

/-- The radius `a = ρ/2` of the lower-mark shell. -/
def markA : ℝ := shellRho / 2

theorem markA_pos : 0 < markA := by unfold markA; linarith [shellRho_pos]

/-- The ratio `β = 4e²` of the lower-mark shell `{a ≤ |x| ≤ βa} = {ρ/2 ≤ |x| ≤ 2ρe²}`. -/
def markBeta : ℝ := 4 * Real.exp 2

theorem markBeta_mul_markA : markBeta * markA = 2 * shellR 2 := by
  simp only [markBeta, markA, shellR]; push_cast; ring

/-- A finite cover of the shell `{a ≤ |x| ≤ βa}` by balls `B(af, a/4)` (`exists_scaled_shell_cover`). -/
def coverF0 (d : ℕ) : Finset (Rd d) :=
  (Hull.exists_scaled_shell_cover (d := d) (show (0 : ℝ) < 1 / 4 by norm_num) markBeta).choose

theorem coverF0_spec {a : ℝ} (ha : 0 < a) (c z : Rd d) (hz1 : a ≤ ‖z - c‖) (hz2 : ‖z - c‖ ≤ markBeta * a) :
    ∃ f ∈ coverF0 d, ‖z - (c + a • f)‖ ≤ 1 / 4 * a :=
  (Hull.exists_scaled_shell_cover (d := d) (show (0 : ℝ) < 1 / 4 by norm_num) markBeta).choose_spec a ha c z
    hz1 hz2

/-- The relevant cover points (`3/4 ≤ |f| ≤ β + 1/4`). -/
def coverF (d : ℕ) : Finset (Rd d) :=
  (coverF0 d).filter fun f => 3 / 4 ≤ ‖f‖ ∧ ‖f‖ ≤ markBeta + 1 / 4

/-- Every point of the scaled shell `{a' ≤ |x − c| ≤ βa'}` is within `a'/4` of a relevant cover point. -/
theorem coverF_spec {a : ℝ} (ha : 0 < a) (c z : Rd d) (hz1 : a ≤ ‖z - c‖) (hz2 : ‖z - c‖ ≤ markBeta * a) :
    ∃ f ∈ coverF d, ‖z - (c + a • f)‖ ≤ 1 / 4 * a := by
  obtain ⟨f, hf, hzf⟩ := coverF0_spec ha c z hz1 hz2
  refine ⟨f, Finset.mem_filter.2 ⟨hf, ?_, ?_⟩, hzf⟩
  · have h1 : ‖z - c‖ ≤ ‖z - (c + a • f)‖ + ‖a • f‖ := by
      calc ‖z - c‖ = ‖(z - (c + a • f)) + a • f‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha] at h1
    by_contra hlt
    push Not at hlt
    nlinarith
  · have h1 : ‖a • f‖ ≤ ‖z - c‖ + ‖z - (c + a • f)‖ := by
      calc ‖a • f‖ = ‖(z - c) - (z - (c + a • f))‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha] at h1
    by_contra hlt
    push Not at hlt
    nlinarith

theorem norm_coverF_ge {f : Rd d} (hf : f ∈ coverF d) : 3 / 4 ≤ ‖f‖ := (Finset.mem_filter.1 hf).2.1

theorem norm_coverF_le {f : Rd d} (hf : f ∈ coverF d) : ‖f‖ ≤ markBeta + 1 / 4 := (Finset.mem_filter.1 hf).2.2

/-! ### The mark annuli -/

/-- Crossing annulus (shell `k − 1`). -/
def annA (d : ℕ) : Set (Rd d) := ann 0 (shellR (-1) / 2) (2 * shellR 0)
/-- Path annulus of `P_k`. -/
def annB1 (d : ℕ) : Set (Rd d) := ann 0 (shellR 0 / 2) (2 * shellR 2)
/-- Path annulus of `P_{k+2}`. -/
def annB2 (d : ℕ) : Set (Rd d) := ann 0 (shellR 2 / 2) (2 * shellR 4)
/-- Around annulus of shell `k + 1`. -/
def annC1 (d : ℕ) : Set (Rd d) := ann 0 (shellR 1 / 2) (2 * shellR 2)
/-- Around annulus of shell `k + 2`. -/
def annC2 (d : ℕ) : Set (Rd d) := ann 0 (shellR 2 / 2) (2 * shellR 3)
/-- Small annulus around the cover point `a f`. -/
def annE (f : Rd d) : Set (Rd d) := ann (markA • f) (markA / 8) (5 * markA / 8)

/-- The region read by the unit mark. -/
def markRegion (d : ℕ) : Set (Rd d) := ann 0 (shellRho / 20) (3 * shellR 4)

theorem isOpen_annA : IsOpen (annA d) := isOpen_ann _ _ _
theorem isOpen_annB1 : IsOpen (annB1 d) := isOpen_ann _ _ _
theorem isOpen_annB2 : IsOpen (annB2 d) := isOpen_ann _ _ _
theorem isOpen_annC1 : IsOpen (annC1 d) := isOpen_ann _ _ _
theorem isOpen_annC2 : IsOpen (annC2 d) := isOpen_ann _ _ _
theorem isOpen_annE (f : Rd d) : IsOpen (annE f) := isOpen_ann _ _ _
theorem isOpen_markRegion : IsOpen (markRegion d) := isOpen_ann _ _ _

/-- A closed annulus inside an open annulus with smaller inner and larger outer radius. -/
theorem annCl_subset_ann {c : Rd d} {a₁ a₂ b₁ b₂ : ℝ} (h1 : b₁ < a₁) (h2 : a₂ < b₂) :
    annCl c a₁ a₂ ⊆ ann c b₁ b₂ := fun _ hx => ⟨h1.trans_le hx.1, hx.2.trans_lt h2⟩

theorem ann_subset_ann {c : Rd d} {a₁ a₂ b₁ b₂ : ℝ} (h1 : b₁ ≤ a₁) (h2 : a₂ ≤ b₂) :
    ann c a₁ a₂ ⊆ ann c b₁ b₂ := fun _ hx => ⟨h1.trans_lt hx.1, hx.2.trans_le h2⟩

theorem sphere_subset_ann {c : Rd d} {r b₁ b₂ : ℝ} (h1 : b₁ < r) (h2 : r < b₂) : sphere c r ⊆ ann c b₁ b₂ :=
  fun x hx => by
    rw [mem_sphere, dist_eq_norm] at hx
    exact ⟨hx ▸ h1, hx ▸ h2⟩

/-! ### The unit mark -/

/-- **The unit mark** of a family `I V` of (internal) metrics on the mark annuli. -/
def markRaw (I : Set (Rd d) → Rd d → Rd d → ℝ≥0∞) : ℝ≥0∞ :=
  max 1 (max (sphInf (I (annA d)) 0 (shellR (-1)) (shellR 0))⁻¹
    (max (2 * sphInf (I (annB2 d)) 0 (shellR 2) (shellR 4) + 2 * aroundRaw (I (annC2 d)) 0 (shellR 2) (shellR 3))
      (max (2 * sphInf (I (annB1 d)) 0 (shellR 0) (shellR 2) + 2 * aroundRaw (I (annC1 d)) 0 (shellR 1) (shellR 2))
        (⨆ f : coverF d, (sphInf (I (annE f.1)) (markA • f.1) (markA / 4) (markA / 2))⁻¹))))

/-- The unit mark of a continuous metric through the Borel chain formula. -/
def markOf (D : ContMetric d) : ℝ≥0∞ := markRaw (fun V => chainInf D V)

/-- The unit mark of a continuous metric through its internal metrics. -/
def markInt (D : ContMetric d) : ℝ≥0∞ := markRaw D.internal

theorem one_le_markRaw (I : Set (Rd d) → Rd d → Rd d → ℝ≥0∞) : 1 ≤ markRaw I := le_max_left _ _

theorem markRaw_congr {I J : Set (Rd d) → Rd d → Rd d → ℝ≥0∞}
    (h : ∀ V, V = annA d ∨ V = annB1 d ∨ V = annB2 d ∨ V = annC1 d ∨ V = annC2 d ∨ (∃ f ∈ coverF d, V = annE f) →
      I V = J V) : markRaw I = markRaw J := by
  unfold markRaw
  rw [h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr (Or.inl rfl))),
    h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
  congr 1; congr 1; congr 1; congr 1
  refine iSup_congr fun f => ?_
  rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨f.1, f.2, rfl⟩)))))]

/-- For length metrics the Borel mark is the internal mark. -/
theorem markOf_eq_markInt {D : ContMetric d} (hL : D.IsLength) : markOf D = markInt D := by
  unfold markOf markInt
  refine markRaw_congr fun V hV => ?_
  have hVo : IsOpen V := by
    rcases hV with rfl | rfl | rfl | rfl | rfl | ⟨f, -, rfl⟩
    exacts [isOpen_annA, isOpen_annB1, isOpen_annB2, isOpen_annC1, isOpen_annC2, isOpen_annE f]
  funext z w
  exact (internal_eq_chainInf D hL hVo z w).symm

/-- **Measurability of the unit mark** in the metric. -/
theorem measurable_markRaw {α : Type*} [MeasurableSpace α] {I : α → Set (Rd d) → Rd d → Rd d → ℝ≥0∞}
    (hI : ∀ V u v, Measurable fun a => I a V u v) : Measurable fun a => markRaw (I a) := by
  unfold markRaw
  refine measurable_const.max (Measurable.max ?_ (Measurable.max ?_ (Measurable.max ?_ ?_)))
  · exact (measurable_sphInf (hI _) _ _ _).inv
  · exact (measurable_const.mul (measurable_sphInf (hI _) _ _ _)).add
      (measurable_const.mul (measurable_aroundRaw (hI _) _ _ _))
  · exact (measurable_const.mul (measurable_sphInf (hI _) _ _ _)).add
      (measurable_const.mul (measurable_aroundRaw (hI _) _ _ _))
  · exact Measurable.iSup fun f => (measurable_sphInf (hI _) _ _ _).inv

theorem measurable_markOf : Measurable (markOf (d := d)) :=
  measurable_markRaw fun V u v => measurable_chainInf_comp measurable_id V u v

/-! ### Comparison (Weyl and scaling) monotonicity -/

/-- If `J ≤ a I` and `I ≤ a J` pointwise on every mark annulus (`1 ≤ a < ∞`), then `markRaw J ≤ a markRaw I`. -/
theorem markRaw_le_mul {I J : Set (Rd d) → Rd d → Rd d → ℝ≥0∞} {a : ℝ≥0∞} (ha1 : 1 ≤ a) (ha : a ≠ ⊤)
    (hJ : ∀ V u v, J V u v ≤ a * I V u v) (hI : ∀ V u v, I V u v ≤ a * J V u v) :
    markRaw J ≤ a * markRaw I := by
  have ha0 : a ≠ 0 := (zero_lt_one.trans_le ha1).ne'
  -- inverse terms
  have hinv : ∀ V c r₁ r₂, (sphInf (J V) c r₁ r₂)⁻¹ ≤ a * (sphInf (I V) c r₁ r₂)⁻¹ := by
    intro V c r₁ r₂
    have h := sphInf_le_mul ha0 ha (hI V) c r₁ r₂
    calc (sphInf (J V) c r₁ r₂)⁻¹ ≤ (a⁻¹ * sphInf (I V) c r₁ r₂)⁻¹ := by
          refine ENNReal.inv_le_inv.2 ?_
          calc a⁻¹ * sphInf (I V) c r₁ r₂ ≤ a⁻¹ * (a * sphInf (J V) c r₁ r₂) := mul_le_mul_right h _
            _ = sphInf (J V) c r₁ r₂ := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 ha, one_mul]
      _ = a * (sphInf (I V) c r₁ r₂)⁻¹ := by
          rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 ha)) (Or.inl (ENNReal.inv_ne_top.2 ha0)), inv_inv]
  -- cost terms
  have hcost : ∀ V W r₁ r₂ s₁ s₂, 2 * sphInf (J V) 0 r₁ r₂ + 2 * aroundRaw (J W) 0 s₁ s₂ ≤
      a * (2 * sphInf (I V) 0 r₁ r₂ + 2 * aroundRaw (I W) 0 s₁ s₂) := by
    intro V W r₁ r₂ s₁ s₂
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_left_comm]; exact mul_le_mul_right (sphInf_le_mul ha0 ha (hJ V) 0 r₁ r₂) _
    · rw [mul_left_comm]; exact mul_le_mul_right (aroundRaw_le_mul ha0 ha (hJ W) 0 s₁ s₂) _
  set M := markRaw I with hM
  have hM1 : (sphInf (I (annA d)) 0 (shellR (-1)) (shellR 0))⁻¹ ≤ M :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hM2 : 2 * sphInf (I (annB2 d)) 0 (shellR 2) (shellR 4) + 2 * aroundRaw (I (annC2 d)) 0 (shellR 2) (shellR 3)
      ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM3 : 2 * sphInf (I (annB1 d)) 0 (shellR 0) (shellR 2) + 2 * aroundRaw (I (annC1 d)) 0 (shellR 1) (shellR 2)
      ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hM4 : ∀ f : coverF d, (sphInf (I (annE f.1)) (markA • f.1) (markA / 4) (markA / 2))⁻¹ ≤ M := fun f =>
    (le_iSup (fun f : coverF d => (sphInf (I (annE f.1)) (markA • f.1) (markA / 4) (markA / 2))⁻¹) f).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hM0 : 1 ≤ M := one_le_markRaw I
  unfold markRaw
  refine max_le (ha1.trans (le_mul_of_one_le_right' hM0)) (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
  · exact (hinv _ _ _ _).trans (mul_le_mul_right hM1 a)
  · exact (hcost _ _ _ _ _ _).trans (mul_le_mul_right hM2 a)
  · exact (hcost _ _ _ _ _ _).trans (mul_le_mul_right hM3 a)
  · exact iSup_le fun f => (hinv _ _ _ _).trans (mul_le_mul_right (hM4 f) a)

end ConformalDimension.Marks
