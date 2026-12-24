import StrongConfluence.MshPoint

/-!
# The mesh, part 2: the costs of the edges

An edge of the mesh, in the coordinates `z + r·` of its first site: the second site is `y`, at the scale `s` (`r·s` in the original coordinates). Horizontal: `s = 1`, `y` a neighbour of `0`. Vertical: `s = 1/2`, `y = 0`.

* `cst ξ q ρ D S R z r y s ω = 𝓛_r^{[z + B̄_{Rr}]}(a, a')`, `cst0` the same for `z = 0`, `r = 1`; `cst_zoom`: `cst` is `cst0` of the setup `zoom S z r.2`.
* `law_pts`: joint law of the noise, of countably many marked points and of countably many codes: the same for all setups; `law_mesh`: in the coordinates `z + r·` it does not depend on `(z,r)`.
* `aemeasurable_cst`, `prob_cst` (law of one cost).
* `cst_finite_local`: `{cst < ∞}` is an event of the noise in `𝒲(cbox z ((‖y‖+1)r), r)`, a region without `R`; `cst_local`: `cst` is a function of the noise in `𝒲(cbox z (max R (‖y‖+1) r), r)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem
open NonposCharge hiding cbox_mono isCompact_cbox
open HigherDimLFPP.DGZ (cbox obox)
open AllChargeCovariance hiding intDist
open NonposCharge.Proofs.Sys (evF)
open scoped ENNReal

namespace StrongConfluence.Msh

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-! ### The joint law -/

/-- **Joint law of the noise with its fields, of marked points and of codes of stripped metrics**: the same for any two setups with the same kernel. -/
theorem law_pts {J I : Type} [Countable J] [Countable I] (y : J → Space d) (s : J → PosReal) {F : I → Closeds (Space d)} (hF : ∀ i, IsCompact (F i : Set (Space d))) {t : I → ℝ} (ht : ∀ i, 0 < t i)
    (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (S' : Setup K P') :
    AEMeasurable (fun ω => (all S ω, (fun j => pt ξ q ρ D S (y j) (s j) ω), fun i => code (F i) (strip ξ q ρ D S (t i) ω))) P ∧
    P.map (fun ω => (all S ω, (fun j => pt ξ q ρ D S (y j) (s j) ω), fun i => code (F i) (strip ξ q ρ D S (t i) ω))) =
      P'.map fun ω => (all S' ω, (fun j => pt ξ q ρ D S' (y j) (s j) ω), fun i => code (F i) (strip ξ q ρ D S' (t i) ω)) := by
  let G : J ⊕ I → Closeds (Space d) := Sum.elim (fun j => bx (y j) (s j / 10 : ℝ)) F
  let u : J ⊕ I → ℝ := Sum.elim (fun j => (s j : ℝ)) t
  have hG : ∀ i, IsCompact (G i : Set (Space d)) := fun i => by
    rcases i with j | i
    · exact isCompact_cbox (y j) _
    · exact hF i
  have hu : ∀ i, 0 < u i := fun i => by
    rcases i with j | i
    · exact (s j).2
    · exact ht i
  have hl := fun {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) => law_codes hG hu hD S S'
  let Φ : (All d × ∀ i, LSCOn (G i)) → All d × (J → Space d) × ∀ i, LSCOn (F i) := fun p => (p.1, (fun j => y j + (s j : ℝ) • (sel K ξ q ρ D (pull (y j) (s j) (p.2 (Sum.inl j))) : Space d)), fun i => p.2 (Sum.inr i))
  have hΦ : Measurable Φ := by
    refine measurable_fst.prodMk (Measurable.prodMk (measurable_pi_iff.2 fun j => ?_) (measurable_pi_iff.2 fun i => (measurable_pi_apply (Sum.inr i)).comp measurable_snd))
    have h4 : Measurable fun f => (sel K ξ q ρ D f : Space d) := measurable_subtype_coe.comp (isSel hD K).1
    have h5 : Continuous fun x : Space d => y j + (s j : ℝ) • x := by fun_prop
    exact h5.measurable.comp (h4.comp ((measurable_pull (y j) (s j)).comp ((measurable_pi_apply (Sum.inl j)).comp measurable_snd)))
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), (fun ω => (all S ω, (fun j => pt ξ q ρ D S (y j) (s j) ω), fun i => code (F i) (strip ξ q ρ D S (t i) ω))) =ᵐ[P]
      Φ ∘ fun ω => (all S ω, fun i => code (G i) (strip ξ q ρ D S (u i) ω)) := fun S => by
    filter_upwards [ae_all_iff.2 fun j => pt_eq_pull hD S (y j) (s j)] with ω h
    exact Prod.ext rfl (Prod.ext (funext h) rfl)
  refine ⟨(hΦ.comp_aemeasurable (hl S).1).congr (key S).symm, ?_⟩
  rw [Measure.map_congr (key S), Measure.map_congr (key S'), ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (hl S).1, ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (hl S').1, (hl S).2]

/-- **The mesh, law.** The noise `W^{z,r}` with its fields, jointly with the marked points and the stripped structures, all in the coordinates `z + r·`, has a law which does not depend on `(z,r)`. -/
theorem law_mesh {J I : Type} [Countable J] [Countable I] (y : J → Space d) (s : J → PosReal) {F : I → Closeds (Space d)} (hF : ∀ i, IsCompact (F i : Set (Space d))) {t : I → ℝ} (ht : ∀ i, 0 < t i)
    (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (S' : Setup K P') (z : Space d) (r : PosReal) :
    P.map (fun ω => (all (zoom S z r.2) ω, (fun j => (r : ℝ)⁻¹ • (pt ξ q ρ D S (z + (r : ℝ) • y j) (r * s j) ω - z)), fun i => code (F i) (affMet 1 r z (strip ξ q ρ D S (r * t i) ω)))) =
      P'.map fun ω => (all S' ω, (fun j => pt ξ q ρ D S' (y j) (s j) ω), fun i => code (F i) (strip ξ q ρ D S' (t i) ω)) := by
  rw [← (law_pts y s hF ht hD (zoom S z r.2) S').2]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 fun j => pt_zoom hD S z (y j) r (s j), ae_all_iff.2 fun i => Sca.strip_zoom hD S z r.2 (ht i)] with ω h1 h2
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun i => ?_))
  · change (r : ℝ)⁻¹ • (pt ξ q ρ D S (z + (r : ℝ) • y j) (r * s j) ω - z) = _
    rw [h1 j, add_sub_cancel_left, inv_smul_smul₀ r.2.ne']
  · change _ = code (F i) (strip ξ q ρ D (zoom S z r.2) (t i) ω)
    rw [h2 i]

/-! ### The costs -/

/-- **the cost of an edge**: `𝓛_r^{[z + B̄_{Rr}]}(a,a')`, `a` the marked point of `z` at the scale `r`, `a'` that of `z + ry` at the scale `rs` -/
def cst (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R : ℝ) (z : Space d) (r : PosReal) (y : Space d) (s : PosReal) (ω : Ω) : ℝ≥0∞ :=
  intDist (strip ξ q ρ D S r ω) (cbox z (R * r)) (pt ξ q ρ D S z r ω) (pt ξ q ρ D S (z + (r : ℝ) • y) (r * s) ω)

/-- the cost in unit coordinates -/
def cst0 (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R : ℝ) (y : Space d) (s : PosReal) (ω : Ω) : ℝ≥0∞ :=
  intDist (strip ξ q ρ D S 1 ω) (cbox 0 R) (pt ξ q ρ D S 0 1 ω) (pt ξ q ρ D S y s ω)

theorem cst_zoom (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (R : ℝ) (z : Space d) (r : PosReal) (y : Space d) (s : PosReal) :
    ∀ᵐ ω ∂P, cst ξ q ρ D S R z r y s ω = cst0 ξ q ρ D (zoom S z r.2) R y s ω := by
  have h0 := pt_zoom hD S z 0 r 1
  rw [smul_zero, add_zero, mul_one] at h0
  filter_upwards [h0, pt_zoom hD S z y r s, zoom_intDist hD S z r 1] with ω h1 h2 h3
  have h4 := h3 (cbox 0 R) (pt ξ q ρ D (zoom S z r.2) 0 1 ω) (pt ξ q ρ D (zoom S z r.2) y s ω)
  rw [image_cbox z r.2, Positive.val_one, mul_one, ← h1, ← h2, mul_comm (r : ℝ) R] at h4
  exact h4.symm

omit [NeZero d] in
theorem measurable_evF (F : Closeds (Space d)) : Measurable fun p : LSCOn F × (Space d × Space d) => evF F p.1 p.2.1 p.2.2 := by
  have := secondCountable_code F
  exact (NonposCharge.Proofs.Sys.lsc_evF F).measurable

theorem cst0_eq (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (R : ℝ) (y : Space d) (s : PosReal) :
    ∀ᵐ ω ∂P, cst0 ξ q ρ D S R y s ω = evF (bx 0 R) (code (bx 0 R) (strip ξ q ρ D S 1 ω)) (pt ξ q ρ D S 0 1 ω) (pt ξ q ρ D S y s ω) := by
  filter_upwards [code_strip_apply_one hD S one_pos (F := bx 0 R) (isCompact_cbox 0 R)] with ω h
  by_cases h1 : pt ξ q ρ D S 0 1 ω ∈ bx (d := d) 0 R ∧ pt ξ q ρ D S y s ω ∈ bx (d := d) 0 R
  · rw [evF, dite_eq_left h1]; exact (h (⟨_, h1.1⟩, ⟨_, h1.2⟩)).symm
  · rw [evF, dite_eq_right h1]
    exact top_le_iff.1 (not_lt.1 fun h2 => h1 (NonposCharge.Proofs.Sys.mem_of_intDist_lt h2))

/-- the cost from the two marked points and the code -/
def evPts (R : ℝ) (p : All d × (Bool → Space d) × (Unit → LSCOn (bx (d := d) 0 R))) : ℝ≥0∞ := evF (bx 0 R) (p.2.2 ()) (p.2.1 false) (p.2.1 true)

omit [NeZero d] in
theorem measurable_evPts (R : ℝ) : Measurable (evPts (d := d) R) := by
  have h1 : Measurable fun p : All d × (Bool → Space d) × (Unit → LSCOn (bx (d := d) 0 R)) => p.2.2 () := (measurable_pi_apply ()).comp (measurable_snd.comp measurable_snd)
  have h2 : ∀ b, Measurable fun p : All d × (Bool → Space d) × (Unit → LSCOn (bx (d := d) 0 R)) => p.2.1 b := fun b => (measurable_pi_apply b).comp (measurable_fst.comp measurable_snd)
  have h3 := h1.prodMk ((h2 false).prodMk (h2 true))
  exact (measurable_evF (bx 0 R)).comp h3

/-- the noise, the two marked points and the code of one edge -/
def edge (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R : ℝ) (y : Space d) (s : PosReal) (ω : Ω) : All d × (Bool → Space d) × (Unit → LSCOn (bx (d := d) 0 R)) :=
  (all S ω, (fun b => pt ξ q ρ D S (cond b y 0) (cond b s 1) ω), fun _ => code (bx 0 R) (strip ξ q ρ D S 1 ω))

theorem law_edge (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (S' : Setup K P') (R : ℝ) (y : Space d) (s : PosReal) :
    AEMeasurable (edge ξ q ρ D S R y s) P ∧ P.map (edge ξ q ρ D S R y s) = P'.map (edge ξ q ρ D S' R y s) :=
  law_pts (fun b : Bool => cond b y 0) (fun b => cond b s 1) (F := fun _ : Unit => bx 0 R) (fun _ => isCompact_cbox 0 R) (t := fun _ => 1) (fun _ => one_pos) hD S S'

theorem cst0_edge (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (R : ℝ) (y : Space d) (s : PosReal) : cst0 ξ q ρ D S R y s =ᵐ[P] evPts R ∘ edge ξ q ρ D S R y s := cst0_eq hD S R y s

/-- the cost in unit coordinates is measurable, with the same law for all setups -/
theorem law_cst0 (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (S' : Setup K P') (R : ℝ) (y : Space d) (s : PosReal) :
    AEMeasurable (cst0 ξ q ρ D S R y s) P ∧ P.map (cst0 ξ q ρ D S R y s) = P'.map (cst0 ξ q ρ D S' R y s) := by
  have h1 := law_edge hD S S' R y s
  have h2 := law_edge hD S' S' R y s
  have hm := measurable_evPts (d := d) R
  refine ⟨(hm.comp_aemeasurable h1.1).congr (cst0_edge hD S R y s).symm, ?_⟩
  rw [Measure.map_congr (cst0_edge hD S R y s), Measure.map_congr (cst0_edge hD S' R y s), ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h1.1, ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h2.1, h1.2]

/-- **the costs are measurable** -/
theorem aemeasurable_cst (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (R : ℝ) (z : Space d) (r : PosReal) (y : Space d) (s : PosReal) : AEMeasurable (cst ξ q ρ D S R z r y s) P :=
  (law_cst0 hD (zoom S z r.2) (zoom S z r.2) R y s).1.congr ((cst_zoom hD S R z r y s).mono fun _ h => h.symm)

/-- **the law of a cost depends neither on `z` nor on `r`** -/
theorem prob_cst (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (S' : Setup K P') (R : ℝ) (z : Space d) (r : PosReal) (y : Space d) (s : PosReal) {A : Set ℝ≥0∞} (hA : MeasurableSet A) :
    P {ω | cst ξ q ρ D S R z r y s ω ∈ A} = P' {ω | cst0 ξ q ρ D S' R y s ω ∈ A} := by
  have h1 := law_cst0 hD (zoom S z r.2) S' R y s
  have h2 := law_cst0 hD S' S' R y s
  have h3 : P {ω | cst ξ q ρ D S R z r y s ω ∈ A} = P {ω | cst0 ξ q ρ D (zoom S z r.2) R y s ω ∈ A} := measure_congr ((cst_zoom hD S R z r y s).mono fun ω h => by
    change (cst ξ q ρ D S R z r y s ω ∈ A) = (cst0 ξ q ρ D (zoom S z r.2) R y s ω ∈ A); rw [h])
  rw [h3]
  change P (cst0 ξ q ρ D (zoom S z r.2) R y s ⁻¹' A) = P' (cst0 ξ q ρ D S' R y s ⁻¹' A)
  rw [← Measure.map_apply_of_aemeasurable h1.1 hA, h1.2, Measure.map_apply_of_aemeasurable h2.1 hA]

/-! ### Finite range -/

omit [NeZero d] in
/-- the region of the second marked point -/
theorem region_sub {c : ℝ} (z y : Space d) (r s : PosReal) (hs : (s : ℝ) ≤ 1) : region c (cbox (z + (r : ℝ) • y) ((r * s : PosReal) / 10 : ℝ)) (r * s : PosReal) ⊆ region c (cbox z ((‖y‖ + 1) * r)) r := by
  have hr : (0 : ℝ) < r := r.2
  have h1 : ((r * s : PosReal) : ℝ) ≤ r := mul_le_of_le_one_right hr.le hs
  refine region_mono le_rfl (fun x hx i => ?_) h1
  have h2 : |x i - (z + (r : ℝ) • y) i| ≤ ((r * s : PosReal) : ℝ) / 10 := hx i
  have h3 : |y i| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y i
  have h4 : x i - z i = (x i - (z + (r : ℝ) • y) i) + r * y i := by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [h4]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hr]
  nlinarith [mul_le_mul_of_nonneg_left h3 hr.le]

/-- both marked points of an edge are functions of the noise in the same region -/
theorem pts_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (z : Space d) (r : PosReal) (y : Space d) (s : PosReal) (hs : (s : ℝ) ≤ 1) :
    ∃ a b : Ω → Space d, Measurable[noiseBlockSigma P S.W (region c (cbox z ((‖y‖ + 1) * r)) r)] a ∧ Measurable[noiseBlockSigma P S.W (region c (cbox z ((‖y‖ + 1) * r)) r)] b ∧
      ∀ᵐ ω ∂P, pt ξ q ρ D S z r ω = a ω ∧ pt ξ q ρ D S (z + (r : ℝ) • y) (r * s) ω = b ω := by
  obtain ⟨a, h1, h2⟩ := pt_local hd hD hc S z r
  obtain ⟨b, h3, h4⟩ := pt_local hd hD hc S (z + (r : ℝ) • y) (r * s)
  have hr : (0 : ℝ) < r := r.2
  refine ⟨a, b, h1.mono (NonposCharge.Proofs.Sys.noise_mono (region_mono le_rfl (cbox_mono z ?_) le_rfl)) le_rfl, h3.mono (NonposCharge.Proofs.Sys.noise_mono (region_sub z y r s hs)) le_rfl, h2.and h4⟩
  nlinarith [mul_nonneg (norm_nonneg y) hr.le]

/-- **`{cost < ∞}` has a range which does not depend on `R`.** -/
theorem cst_finite_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (R : ℝ) (z : Space d) (r : PosReal) (y : Space d) (s : PosReal) (hs : (s : ℝ) ≤ 1) :
    ∃ B, MeasurableSet[noiseBlockSigma P S.W (region c (cbox z ((‖y‖ + 1) * r)) r)] B ∧ ∀ᵐ ω ∂P, cst ξ q ρ D S R z r y s ω < ∞ ↔ ω ∈ B := by
  obtain ⟨a, b, ha, hb, h⟩ := pts_local hd hD hc S z r y s hs
  obtain ⟨B, h1, h2⟩ := finite_local hd hD S r.2 (isCompact_cbox z (R * r)) (measurableSet_region c (isCompact_cbox z _) r) ha hb
  exact ⟨B, h1, by filter_upwards [h, h2] with ω h3 h4; rw [cst, h3.1, h3.2]; exact h4⟩

/-- **The cost has the range `max R (‖y‖ + 1)`**, and so has the event `{cost ≤ M}`. -/
theorem cst_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (R : ℝ) (z : Space d) (r : PosReal) (y : Space d) (s : PosReal) (hs : (s : ℝ) ≤ 1) :
    ∃ G : Ω → ℝ≥0∞, Measurable[noiseBlockSigma P S.W (region c (cbox z (max R (‖y‖ + 1) * r)) r)] G ∧ ∀ᵐ ω ∂P, cst ξ q ρ D S R z r y s ω = G ω := by
  obtain ⟨a, b, ha, hb, h⟩ := pts_local hd hD hc S z r y s hs
  have hm : noiseBlockSigma P S.W (region c (cbox z ((‖y‖ + 1) * r)) r) ≤ noiseBlockSigma P S.W (region c (cbox z (max R (‖y‖ + 1) * r)) r) :=
    NonposCharge.Proofs.Sys.noise_mono (region_mono le_rfl (cbox_mono z (mul_le_mul_of_nonneg_right (le_max_right _ _) r.2.le)) le_rfl)
  obtain ⟨G, h1, h2⟩ := dist_local hd hD hc S r.2 (isCompact_cbox z (R * r)) (w := fun _ => 1) continuous_const (fun _ => one_pos) (measurableSet_region c (isCompact_cbox z _) r)
    (region_mono le_rfl (cbox_mono z (mul_le_mul_of_nonneg_right (le_max_left R (‖y‖ + 1)) r.2.le)) le_rfl) (ha.mono hm le_rfl) (hb.mono hm le_rfl)
  exact ⟨G, h1, by filter_upwards [h, h2, strip_reg hD S r.2] with ω h3 h4 h5; rw [cst, h3.1, h3.2, ← h4, strip_one S h5]⟩

end StrongConfluence.Msh
