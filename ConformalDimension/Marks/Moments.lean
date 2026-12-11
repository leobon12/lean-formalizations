import ConformalDimension.Marks.Link
import ConformalDimension.Inputs.MetricTails

/-!
# (M2): moments of the unit mark (packet PB7, blueprint B §B6)

* `markRaw_rpow_le`: `𝔐^p ≤ 1 + Σ (components)^p` (`p ≥ 1`), the components being the inverse crossing costs of
  the shells, the crossing and around costs, and the inverse lower marks.
* `mk*_le`: for a length metric each component is bounded by the corresponding `acrossDist⁻¹`, `setDistIn`,
  `aroundDist` of HigherDimLQGMetric (deterministic).
* `lintegral_rpow_le_of_le_mul`: `E T^p ≤ (E R^{2p})^{1/2} (E E^{2p})^{1/2}` when `T ≤ R E` (Cauchy–Schwarz with a
  measurable positive weight `E`; `R` need not be measurable).
* `lintegral_exp_mul_of_hasGaussianLaw`: exponential moments of centred Gaussians.
* **(M2)** `lintegral_markOf_rpow_le`: for every `p ≥ 1` there is `C` such that for every whole-space LGF `h`,
  `E 𝔐(L_h)^p ≤ C (1 + E e^{4pξ|h₁(0)|})` (`MetricTails`, P-TAILS, and the Gaussian sphere-average differences of
  HigherDimLQGMetric); in particular `E 𝔐(L_{h − h₁(0)})^p ≤ 2C` (`lintegral_markOf_normalized_rpow_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace ConformalDimension.Marks

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### The components of the mark -/

/-- Inverse crossing cost of the shell `(ρe^{−1}, ρ)`. -/
def mkA (I : Set (Rd d) → Rd d → Rd d → ℝ≥0∞) : ℝ≥0∞ := (sphInf (I (annA d)) 0 (shellR (-1)) (shellR 0))⁻¹
/-- Crossing cost of the shell `(ρe², ρe⁴)`. -/
def mkB2 (I : Set (Rd d) → Rd d → Rd d → ℝ≥0∞) : ℝ≥0∞ := sphInf (I (annB2 d)) 0 (shellR 2) (shellR 4)
/-- Around cost of the shell `(ρe², ρe³)`. -/
def mkC2 (I : Set (Rd d) → Rd d → Rd d → ℝ≥0∞) : ℝ≥0∞ := aroundRaw (I (annC2 d)) 0 (shellR 2) (shellR 3)
/-- Crossing cost of the shell `(ρ, ρe²)`. -/
def mkB1 (I : Set (Rd d) → Rd d → Rd d → ℝ≥0∞) : ℝ≥0∞ := sphInf (I (annB1 d)) 0 (shellR 0) (shellR 2)
/-- Around cost of the shell `(ρe, ρe²)`. -/
def mkC1 (I : Set (Rd d) → Rd d → Rd d → ℝ≥0∞) : ℝ≥0∞ := aroundRaw (I (annC1 d)) 0 (shellR 1) (shellR 2)
/-- Inverse lower mark of the ball around `markA • f`. -/
def mkE (I : Set (Rd d) → Rd d → Rd d → ℝ≥0∞) (f : Rd d) : ℝ≥0∞ :=
  (sphInf (I (annE f)) (markA • f) (markA / 4) (markA / 2))⁻¹

theorem markRaw_eq (I : Set (Rd d) → Rd d → Rd d → ℝ≥0∞) :
    markRaw I = max 1 (max (mkA I) (max (2 * mkB2 I + 2 * mkC2 I) (max (2 * mkB1 I + 2 * mkC1 I)
      (⨆ f : coverF d, mkE I f.1)))) := rfl

theorem max_rpow_le (a b : ℝ≥0∞) (p : ℝ) : max a b ^ p ≤ a ^ p + b ^ p := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

theorem two_mul_add_rpow_le (x y : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (2 * x + 2 * y) ^ p ≤ 2 ^ (2 * p) * (x ^ p + y ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0, ← mul_add, ← mul_assoc,
    ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) _

theorem iSup_rpow_le_sum {ι : Type*} [Fintype ι] (X : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, X i) ^ p ≤ ∑ i, X i ^ p := by
  have h1 : (⨆ i, X i) ≤ (∑ i, X i ^ p) ^ p⁻¹ := by
    refine iSup_le fun i => ?_
    calc X i = (X i ^ p) ^ p⁻¹ := (ENNReal.rpow_rpow_inv hp.ne' _).symm
      _ ≤ (∑ i, X i ^ p) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun j => X j ^ p) (fun j _ => zero_le)
          (Finset.mem_univ i)) (inv_nonneg.2 hp.le)
  calc (⨆ i, X i) ^ p ≤ ((∑ i, X i ^ p) ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow h1 hp.le
    _ = ∑ i, X i ^ p := ENNReal.rpow_inv_rpow hp.ne' _

/-- **`𝔐^p ≤ 1 + Σ components^p`** (`p ≥ 1`). -/
theorem markRaw_rpow_le (I : Set (Rd d) → Rd d → Rd d → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    markRaw I ^ p ≤ 1 + mkA I ^ p + 2 ^ (2 * p) * (mkB2 I ^ p + mkC2 I ^ p) +
      2 ^ (2 * p) * (mkB1 I ^ p + mkC1 I ^ p) + ∑ f : coverF d, mkE I f.1 ^ p := by
  have hp0 : 0 ≤ p := by linarith
  rw [markRaw_eq]
  refine (max_rpow_le _ _ p).trans ?_
  rw [ENNReal.one_rpow]
  simp only [add_assoc]
  refine add_le_add le_rfl ((max_rpow_le _ _ p).trans (add_le_add le_rfl ?_))
  refine (max_rpow_le _ _ p).trans (add_le_add (two_mul_add_rpow_le _ _ hp) ?_)
  refine (max_rpow_le _ _ p).trans (add_le_add (two_mul_add_rpow_le _ _ hp) ?_)
  exact iSup_rpow_le_sum _ (by linarith)

/-! ### Deterministic comparison with HigherDimLQGMetric's shell distances -/

theorem mkA_le (D : ContMetric d) : mkA D.internal ≤ (acrossDist D 0 (shellR (-1)) (shellR 0))⁻¹ :=
  ENNReal.inv_le_inv.2 (acrossDist_le_sphInf D _ 0 (shellR_pos _).le (shellR_pos _).le)

theorem mkE_le (D : ContMetric d) (f : Rd d) : mkE D.internal f ≤ (acrossDist D (markA • f) (markA / 4) (markA / 2))⁻¹ :=
  ENNReal.inv_le_inv.2 (acrossDist_le_sphInf D _ _ (by have := markA_pos; positivity)
    (by have := markA_pos; positivity))

theorem mkB2_le {D : ContMetric d} (hL : D.IsLength) :
    mkB2 D.internal ≤ setDistIn D (annB2 d) (sphere 0 (shellR 2)) (sphere 0 (shellR 4)) := by
  have h24 := shellR_lt (show (2 : ℤ) < 4 by norm_num)
  have h2 := shellR_pos 2
  have h4 := shellR_pos 4
  exact sphInf_le_setDistIn hL isOpen_annB2 h2 h4 (sphere_subset_ann (by linarith) (by linarith))
    (sphere_subset_ann (by linarith) (by linarith))

theorem mkB1_le {D : ContMetric d} (hL : D.IsLength) :
    mkB1 D.internal ≤ setDistIn D (annB1 d) (sphere 0 (shellR 0)) (sphere 0 (shellR 2)) := by
  have h02 := shellR_lt (show (0 : ℤ) < 2 by norm_num)
  have h0 := shellR_pos 0
  have h2 := shellR_pos 2
  exact sphInf_le_setDistIn hL isOpen_annB1 h0 h2 (sphere_subset_ann (by linarith) (by linarith))
    (sphere_subset_ann (by linarith) (by linarith))

theorem mkC2_le {D : ContMetric d} (hL : D.IsLength) : mkC2 D.internal ≤ aroundDist D 0 (shellR 2) (shellR 3) := by
  have h2 := shellR_pos 2
  have h3 := shellR_pos 3
  exact aroundRaw_le_aroundDist hL (ann_subset_ann (by linarith) (by linarith))

theorem mkC1_le {D : ContMetric d} (hL : D.IsLength) : mkC1 D.internal ≤ aroundDist D 0 (shellR 1) (shellR 2) := by
  have h1 := shellR_pos 1
  have h2 := shellR_pos 2
  exact aroundRaw_le_aroundDist hL (ann_subset_ann (by linarith) (by linarith))

/-! ### Probabilistic helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Cauchy–Schwarz with a weight**: if `T ≤ R E` a.s. with `E` measurable, positive and finite, then
`E T^p ≤ (E R^{2p})^{1/2} (E E^{2p})^{1/2}` (`R` need not be measurable). -/
theorem lintegral_rpow_le_of_le_mul {T R E : Ω → ℝ≥0∞} (hT : AEMeasurable T P) (hE : AEMeasurable E P)
    (hE0 : ∀ ω, E ω ≠ 0) (hEt : ∀ ω, E ω ≠ ⊤) (hle : ∀ᵐ ω ∂P, T ω ≤ R ω * E ω) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, T ω ^ p ∂P ≤ (∫⁻ ω, R ω ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, E ω ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) := by
  set g : Ω → ℝ≥0∞ := fun ω => T ω ^ p * (E ω ^ p)⁻¹
  set f : Ω → ℝ≥0∞ := fun ω => E ω ^ p
  have hEp0 : ∀ ω, E ω ^ p ≠ 0 := fun ω => (ENNReal.rpow_pos (pos_iff_ne_zero.2 (hE0 ω)) (hEt ω)).ne'
  have hEpt : ∀ ω, E ω ^ p ≠ ⊤ := fun ω => ENNReal.rpow_ne_top_of_nonneg hp.le (hEt ω)
  have hTg : ∀ ω, T ω ^ p = (g * f) ω := fun ω => by
    simp only [g, f, Pi.mul_apply, mul_assoc, ENNReal.inv_mul_cancel (hEp0 ω) (hEpt ω), mul_one]
  have hgm : AEMeasurable g P := (hT.pow_const p).mul (hE.pow_const p).inv
  have hfm : AEMeasurable f P := hE.pow_const p
  have hgR : ∀ᵐ ω ∂P, g ω ^ (2 : ℝ) ≤ R ω ^ (2 * p) := by
    filter_upwards [hle] with ω hω
    have h1 : g ω ≤ R ω ^ p := by
      have := ENNReal.rpow_le_rpow hω hp.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le] at this
      calc g ω ≤ R ω ^ p * E ω ^ p * (E ω ^ p)⁻¹ := mul_le_mul_left this _
        _ = R ω ^ p := by rw [mul_assoc, ENNReal.mul_inv_cancel (hEp0 ω) (hEpt ω), mul_one]
    calc g ω ^ (2 : ℝ) ≤ (R ω ^ p) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
      _ = R ω ^ (2 * p) := by rw [← ENNReal.rpow_mul, mul_comm]
  have hfE : ∀ ω, f ω ^ (2 : ℝ) = E ω ^ (2 * p) := fun ω => by
    simp only [f]; rw [← ENNReal.rpow_mul, mul_comm]
  calc ∫⁻ ω, T ω ^ p ∂P = ∫⁻ ω, (g * f) ω ∂P := lintegral_congr fun ω => hTg ω
    _ ≤ (∫⁻ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hgm hfm
    _ ≤ (∫⁻ ω, R ω ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, E ω ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) := by
        gcongr ?_ * ?_
        · exact ENNReal.rpow_le_rpow (lintegral_mono_ae hgR) (by norm_num)
        · exact le_of_eq (by simp only [hfE])

/-- Cauchy–Schwarz for two measurable functions. -/
theorem lintegral_mul_le_sqrt {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f P) (hg : AEMeasurable g P) :
    ∫⁻ ω, f ω * g ω ∂P ≤ (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hf hg

/-- **Exponential moments of a centred Gaussian**: `E e^{tG} = e^{t² Var G / 2}`. -/
theorem lintegral_exp_mul_of_hasGaussianLaw {G : Ω → ℝ} (hG : HasGaussianLaw G P) (h0 : ∫ ω, G ω ∂P = 0)
    (t : ℝ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * G ω)) ∂P = ENNReal.ofReal (Real.exp (t ^ 2 * Var[G; P] / 2)) := by
  have hm : AEMeasurable G P := hG.aemeasurable
  have hmap := hG.map_eq_gaussianReal
  rw [h0] at hmap
  have hint : Integrable (fun x : ℝ => Real.exp (t * x)) (P.map G) := by
    rw [hmap]; exact integrable_exp_mul_gaussianReal t
  rw [← lintegral_map' (f := fun x : ℝ => ENNReal.ofReal (Real.exp (t * x))) (by fun_prop) hm,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => (Real.exp_pos _).le), hmap]
  have := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := Var[G; P].toNNReal)) t
  simp only [mgf, id] at this
  rw [this, Real.coe_toNNReal _ (variance_nonneg _ _)]
  congr 2
  ring

theorem lintegral_exp_mul_le_of_hasGaussianLaw {G : Ω → ℝ} (hG : HasGaussianLaw G P) (h0 : ∫ ω, G ω ∂P = 0)
    {V : ℝ} (hV : Var[G; P] ≤ V) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * G ω)) ∂P ≤ ENNReal.ofReal (Real.exp (t ^ 2 * V / 2)) := by
  rw [lintegral_exp_mul_of_hasGaussianLaw hG h0 t]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := sq_nonneg t
  nlinarith

/-- `x^r ≤ 1 + x` for `0 ≤ r ≤ 1`. -/
theorem rpow_le_one_add {x : ℝ≥0∞} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : x ^ r ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · exact (ENNReal.rpow_le_one h hr0).trans le_self_add
  · exact ((ENNReal.rpow_le_rpow_of_exponent_le h hr1).trans_eq (ENNReal.rpow_one x)).trans le_add_self

end Helpers


/-! ### Packaged component bound -/

section Component

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem one_add_rpow_le {x : ℝ≥0∞} {r : ℝ} (hr1 : r ≤ 1) : (1 + x) ^ r ≤ 1 + x :=
  ((ENNReal.rpow_le_rpow_of_exponent_le le_self_add hr1).trans_eq (ENNReal.rpow_one _))

/-- A component `T ≤ R E` with `E R^{2p} ≤ C_R` and `E E^{2p} ≤ c_E (1 + Λ)` has
`E T^p ≤ C_R^{1/2} c_E^{1/2} (1 + Λ)`. -/
theorem component_le {T R E : Ω → ℝ≥0∞} (hT : AEMeasurable T P) (hE : AEMeasurable E P) (hE0 : ∀ ω, E ω ≠ 0)
    (hEt : ∀ ω, E ω ≠ ⊤) (hle : ∀ᵐ ω ∂P, T ω ≤ R ω * E ω) {p : ℝ} (hp : 0 < p) {CR : ℝ≥0∞}
    (hR : ∫⁻ ω, R ω ^ (2 * p) ∂P ≤ CR) {cE Λ : ℝ≥0∞} (hEb : ∫⁻ ω, E ω ^ (2 * p) ∂P ≤ cE * (1 + Λ)) :
    ∫⁻ ω, T ω ^ p ∂P ≤ CR ^ (1 / 2 : ℝ) * cE ^ (1 / 2 : ℝ) * (1 + Λ) := by
  refine (lintegral_rpow_le_of_le_mul hT hE hE0 hEt hle hp).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' (ENNReal.rpow_le_rpow hR (by norm_num)) ?_
  calc (∫⁻ ω, E ω ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) ≤ (cE * (1 + Λ)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hEb (by norm_num)
    _ = cE ^ (1 / 2 : ℝ) * (1 + Λ) ^ (1 / 2 : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ ≤ cE ^ (1 / 2 : ℝ) * (1 + Λ) := mul_le_mul_right (one_add_rpow_le (by norm_num)) _

theorem ofReal_exp_rpow (x : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    ENNReal.ofReal (Real.exp x) ^ q = ENNReal.ofReal (Real.exp (q * x)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq, ← Real.exp_mul, mul_comm]

/-- Level weights: `E (e^{c X})^{2p} ≤ E e^{4pξ|X|}` for `|c| ≤ ξ`. -/
theorem lintegral_level_le {X : Ω → ℝ} {c ξ' : ℝ} (hc : |c| ≤ ξ') {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω)) ^ (2 * p) ∂P ≤
      1 * (1 + ∫⁻ ω, ENNReal.ofReal (Real.exp (4 * p * ξ' * |X ω|)) ∂P) := by
  rw [one_mul]
  refine le_trans (lintegral_mono fun ω => ?_) le_add_self
  rw [ofReal_exp_rpow _ (by linarith)]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 : 2 * p * (c * X ω) ≤ 2 * p * (|c| * |X ω|) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |c| * |X ω| ≤ ξ' * |X ω| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have h3 : 0 ≤ ξ' * |X ω| := (mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans h2
  have h4 : 2 * p * (|c| * |X ω|) ≤ 2 * p * (ξ' * |X ω|) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h5 : 0 ≤ 2 * p * (ξ' * |X ω|) := mul_nonneg (by linarith) h3
  calc 2 * p * (c * X ω) ≤ 2 * p * (ξ' * |X ω|) := h1.trans h4
    _ ≤ 2 * p * (ξ' * |X ω|) + 2 * p * (ξ' * |X ω|) := le_add_of_nonneg_right h5
    _ = 4 * p * ξ' * |X ω| := by ring

end Component

/-! ### (M2) -/

/-- Spheres of positive radius are nontrivial (`d ≥ 1`). -/
theorem sphere_nontrivial_of_pos (hd : 0 < d) {r : ℝ} (hr : 0 < r) : (sphere (0 : Rd d) r).Nontrivial := by
  let u : Rd d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hx : ‖r • u‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
  refine ⟨r • u, by simpa using hx, -(r • u), by simpa using hx, fun he => ?_⟩
  have h2 : (2 : ℝ) • (r • u) = 0 := by
    rw [two_smul]; nth_rewrite 2 [he]; exact add_neg_cancel _
  have := congrArg norm h2
  rw [norm_smul, hx, norm_zero, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
  linarith

theorem affineSet_one_zero (S : Set (Rd d)) : affineSet 1 0 S = S := by
  unfold affineSet; simp

theorem rank_lt_of_two_le (hd : 2 ≤ d) : 1 < Module.rank ℝ (Rd d) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (show 1 < d by omega)

variable {ξ Q : ℝ} {D L : DistRd d → ContMetric d}

theorem sNorm_one (g : DistRd d) (z : Rd d) : sNorm ξ Q g 1 z = Real.exp (ξ * sphereAvg g 1 z) := by
  rw [sNorm, Real.one_rpow, one_mul]


theorem internal_eq_chainInf_fun {D : ContMetric d} (hL : D.IsLength) {V : Set (Rd d)} (hV : IsOpen V) :
    D.internal V = chainInf D V :=
  funext fun z => funext fun w => internal_eq_chainInf D hL hV z w

theorem inv_eq_ofReal_div_mul (x : ℝ) (X : ℝ≥0∞) :
    X⁻¹ = ENNReal.ofReal (Real.exp x) / X * ENNReal.ofReal (Real.exp (-x)) := by
  rw [div_eq_mul_inv, mul_comm (ENNReal.ofReal _), mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, mul_one]

theorem eq_div_ofReal_mul (x : ℝ) (X : ℝ≥0∞) :
    X = X / ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp x) :=
  (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 (Real.exp_pos x)).ne' ENNReal.ofReal_ne_top).symm


/-- **(M2)**: for every `p ≥ 1` there is a finite `C` such that for every whole-space LGF `h` (any probability
space), `E 𝔐(L_h)^p ≤ C (1 + E e^{4pξ|h₁(0)|})`. -/
theorem lintegral_markOf_rpow_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hQ : 0 ≤ Q) (hD : IsStrongExpMetric d ξ Q D)
    (hL : Covariant.IsCovariantVersion d ξ Q D L) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∫⁻ ω, markOf (L (h ω)) ^ p ∂P ≤
        C * (1 + ∫⁻ ω, ENNReal.ofReal (Real.exp (4 * p * ξ * |sphereAvg (h ω) 1 0|)) ∂P) := by
  have hT := strong_metricTails_of_nonneg hd hξ hQ hD
  have hp0 : 0 < p := by linarith
  have h2p : 0 < 2 * p := by linarith
  have hrank := rank_lt_of_two_le hd
  have hd0 : 0 < d := by omega
  have hA := markA_pos
  have r0 := shellR_pos 0
  have r1 := shellR_pos 1
  have r2 := shellR_pos 2
  have r3 := shellR_pos 3
  have r4 := shellR_pos 4
  have r24 := shellR_lt (show (2 : ℤ) < 4 by norm_num)
  have r02 := shellR_lt (show (0 : ℤ) < 2 by norm_num)
  obtain ⟨CA, hCA⟩ := hT.across_negMoment (shellR_pos (-1)) (shellR_lt (show (-1 : ℤ) < 0 by norm_num)) h2p
  obtain ⟨CE, hCE⟩ := hT.across_negMoment (a := markA / 4) (b := markA / 2) (by positivity) (by linarith) h2p
  obtain ⟨CC2, hCC2⟩ := hT.around_moment r2 (shellR_lt (show (2 : ℤ) < 3 by norm_num)) h2p
  obtain ⟨CC1, hCC1⟩ := hT.around_moment r1 (shellR_lt (show (1 : ℤ) < 2 by norm_num)) h2p
  obtain ⟨CB2, hCB2⟩ := hT.cross_moment (U := annB2 d) (K₁ := sphere 0 (shellR 2)) (K₂ := sphere 0 (shellR 4))
    isOpen_annB2 (config_isConnected_ann hd 0 (by positivity) (by linarith))
    (isCompact_sphere _ _) (isConnected_sphere hrank 0 r2.le) (sphere_nontrivial_of_pos hd0 r2)
    (isCompact_sphere _ _) (isConnected_sphere hrank 0 r4.le) (sphere_nontrivial_of_pos hd0 r4)
    (sphere_subset_ann (by linarith) (by linarith)) (sphere_subset_ann (by linarith) (by linarith)) h2p
  obtain ⟨CB1, hCB1⟩ := hT.cross_moment (U := annB1 d) (K₁ := sphere 0 (shellR 0)) (K₂ := sphere 0 (shellR 2))
    isOpen_annB1 (config_isConnected_ann hd 0 (by positivity) (by linarith))
    (isCompact_sphere _ _) (isConnected_sphere hrank 0 r0.le) (sphere_nontrivial_of_pos hd0 r0)
    (isCompact_sphere _ _) (isConnected_sphere hrank 0 r2.le) (sphere_nontrivial_of_pos hd0 r2)
    (sphere_subset_ann (by linarith) (by linarith)) (sphere_subset_ann (by linarith) (by linarith)) h2p
  obtain ⟨K, hK⟩ := exists_variance_sphereAvg_sub_le.{0} hd
  set V : ℝ := 2 * max 0 (Real.log (markA * (markBeta + 1 / 4))) + K with hV
  set cG : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((-(4 * p * ξ)) ^ 2 * |V| / 2)) with hcG
  set C : ℝ≥0∞ := 1 + ENNReal.ofReal CA ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ) +
    2 ^ (2 * p) * (ENNReal.ofReal CB2 ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ) + ENNReal.ofReal CC2 ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ)) +
    2 ^ (2 * p) * (ENNReal.ofReal CB1 ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ) + ENNReal.ofReal CC1 ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ)) +
    (Fintype.card (coverF d) : ℝ≥0∞) * (ENNReal.ofReal CE ^ (1 / 2 : ℝ) * cG ^ (1 / 2 : ℝ)) with hC
  have hcG1 : 1 ≤ cG := ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  refine ⟨C, by simp only [hC]; finiteness, fun {Ω} _ P _ h hh => ?_⟩
  have hhm : Measurable h := hh.measurable
  have hLh : Measurable fun ω => L (h ω) := hL.measurable.comp hhm
  have hmm : ∀ z : Rd d, Measurable fun ω => sphereAvg (h ω) 1 z := fun z =>
    (measurable_sphereAvg_left 1 z).comp hhm
  set Λ := ∫⁻ ω, ENNReal.ofReal (Real.exp (4 * p * ξ * |sphereAvg (h ω) 1 0|)) ∂P with hΛ
  set I : Ω → Set (Rd d) → Rd d → Rd d → ℝ≥0∞ := fun ω V => chainInf (L (h ω)) V with hI_def
  have hI : ∀ V u v, Measurable fun ω => I ω V u v := fun V u v => measurable_chainInf_comp hLh V u v
  have hlgf := hh.isLGFPlusCont
  have hae : ∀ᵐ ω ∂P, (L (h ω)).IsLength ∧ L (h ω) = D (h ω) :=
    (hL.ae_isLength hD P hlgf).and (hL.ae_eq P hlgf)
  have mA : Measurable fun ω => mkA (I ω) := (measurable_sphInf (hI _) _ _ _).inv
  have mB2 : Measurable fun ω => mkB2 (I ω) := measurable_sphInf (hI _) _ _ _
  have mC2 : Measurable fun ω => mkC2 (I ω) := measurable_aroundRaw (hI _) _ _ _
  have mB1 : Measurable fun ω => mkB1 (I ω) := measurable_sphInf (hI _) _ _ _
  have mC1 : Measurable fun ω => mkC1 (I ω) := measurable_aroundRaw (hI _) _ _ _
  have mE : ∀ f, Measurable fun ω => mkE (I ω) f := fun f => (measurable_sphInf (hI _) _ _ _).inv
  have hEm : ∀ (c : ℝ) (z : Rd d), AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (c * sphereAvg (h ω) 1 z))) P :=
    fun c z => (Real.measurable_exp.comp (measurable_const.mul (hmm z))).ennreal_ofReal.aemeasurable
  have hlevel : ∀ c : ℝ, |c| ≤ ξ →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * sphereAvg (h ω) 1 0)) ^ (2 * p) ∂P ≤ 1 * (1 + Λ) :=
    fun c hc => lintegral_level_le hc hp0
  have hξabs : |ξ| ≤ ξ := (abs_of_pos hξ).le
  have hξabs' : |-ξ| ≤ ξ := by rw [abs_neg]; exact hξabs
  -- the components
  have bA : ∫⁻ ω, mkA (I ω) ^ p ∂P ≤ ENNReal.ofReal CA ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ) * (1 + Λ) := by
    refine component_le mA.aemeasurable (hEm (-ξ) 0) (fun ω => ofReal_exp_ne_zero _) (fun ω => ENNReal.ofReal_ne_top)
      ?_ hp0 (hCA P h hh 1 one_pos 0) (hlevel _ hξabs')
    filter_upwards [hae] with ω hω
    obtain ⟨hlen, heq⟩ := hω
    have e : mkA (I ω) = mkA (L (h ω)).internal := by
      simp only [mkA, hI_def, internal_eq_chainInf_fun hlen isOpen_annA]
    rw [e, sNorm_one, mul_one, mul_one, ← heq, neg_mul, ← inv_eq_ofReal_div_mul]
    exact mkA_le _
  have bB2 : ∫⁻ ω, mkB2 (I ω) ^ p ∂P ≤ ENNReal.ofReal CB2 ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ) * (1 + Λ) := by
    refine component_le mB2.aemeasurable (hEm ξ 0) (fun ω => ofReal_exp_ne_zero _) (fun ω => ENNReal.ofReal_ne_top)
      ?_ hp0 (hCB2 P h hh 1 one_pos 0) (hlevel _ hξabs)
    filter_upwards [hae] with ω hω
    obtain ⟨hlen, heq⟩ := hω
    have e : mkB2 (I ω) = mkB2 (L (h ω)).internal := by
      simp only [mkB2, hI_def, internal_eq_chainInf_fun hlen isOpen_annB2]
    rw [e, sNorm_one, affineSet_one_zero, affineSet_one_zero, affineSet_one_zero, ← heq, ← eq_div_ofReal_mul]
    exact mkB2_le hlen
  have bC2 : ∫⁻ ω, mkC2 (I ω) ^ p ∂P ≤ ENNReal.ofReal CC2 ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ) * (1 + Λ) := by
    refine component_le mC2.aemeasurable (hEm ξ 0) (fun ω => ofReal_exp_ne_zero _) (fun ω => ENNReal.ofReal_ne_top)
      ?_ hp0 (hCC2 P h hh 1 one_pos 0) (hlevel _ hξabs)
    filter_upwards [hae] with ω hω
    obtain ⟨hlen, heq⟩ := hω
    have e : mkC2 (I ω) = mkC2 (L (h ω)).internal := by
      simp only [mkC2, hI_def, internal_eq_chainInf_fun hlen isOpen_annC2]
    rw [e, sNorm_one, mul_one, mul_one, ← heq, ← eq_div_ofReal_mul]
    exact mkC2_le hlen
  have bB1 : ∫⁻ ω, mkB1 (I ω) ^ p ∂P ≤ ENNReal.ofReal CB1 ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ) * (1 + Λ) := by
    refine component_le mB1.aemeasurable (hEm ξ 0) (fun ω => ofReal_exp_ne_zero _) (fun ω => ENNReal.ofReal_ne_top)
      ?_ hp0 (hCB1 P h hh 1 one_pos 0) (hlevel _ hξabs)
    filter_upwards [hae] with ω hω
    obtain ⟨hlen, heq⟩ := hω
    have e : mkB1 (I ω) = mkB1 (L (h ω)).internal := by
      simp only [mkB1, hI_def, internal_eq_chainInf_fun hlen isOpen_annB1]
    rw [e, sNorm_one, affineSet_one_zero, affineSet_one_zero, affineSet_one_zero, ← heq, ← eq_div_ofReal_mul]
    exact mkB1_le hlen
  have bC1 : ∫⁻ ω, mkC1 (I ω) ^ p ∂P ≤ ENNReal.ofReal CC1 ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ) * (1 + Λ) := by
    refine component_le mC1.aemeasurable (hEm ξ 0) (fun ω => ofReal_exp_ne_zero _) (fun ω => ENNReal.ofReal_ne_top)
      ?_ hp0 (hCC1 P h hh 1 one_pos 0) (hlevel _ hξabs)
    filter_upwards [hae] with ω hω
    obtain ⟨hlen, heq⟩ := hω
    have e : mkC1 (I ω) = mkC1 (L (h ω)).internal := by
      simp only [mkC1, hI_def, internal_eq_chainInf_fun hlen isOpen_annC1]
    rw [e, sNorm_one, mul_one, mul_one, ← heq, ← eq_div_ofReal_mul]
    exact mkC1_le hlen
  have bE : ∀ f : coverF d, ∫⁻ ω, mkE (I ω) f.1 ^ p ∂P ≤
      ENNReal.ofReal CE ^ (1 / 2 : ℝ) * cG ^ (1 / 2 : ℝ) * (1 + Λ) := by
    intro f
    set z : Rd d := markA • f.1 with hz
    have hzpos : 0 < ‖z‖ := by
      rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos hA]
      exact mul_pos hA (lt_of_lt_of_le (by norm_num) (norm_coverF_ge f.2))
    have hzle : ‖z‖ ≤ markA * (markBeta + 1 / 4) := by
      rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos hA]
      exact mul_le_mul_of_nonneg_left (norm_coverF_le f.2) hA.le
    obtain ⟨hGl, hG0⟩ := hh.hasGaussianLaw_sphereAvg_sub hd one_pos one_pos z 0
    have hVar : Var[fun ω => sphereAvg (h ω) 1 z - sphereAvg (h ω) 1 0; P] ≤ |V| := by
      have h1 := (hK hh one_pos one_pos z 0).1 le_rfl
      refine h1.trans (le_trans ?_ (le_abs_self V))
      rw [hV, div_one, Real.log_one, zero_add, sub_zero, div_one]
      have := Real.log_le_log hzpos hzle
      have h3 : max 0 (Real.log ‖z‖) ≤ max 0 (Real.log (markA * (markBeta + 1 / 4))) := max_le_max le_rfl this
      linarith
    refine component_le (mE f.1).aemeasurable (hEm (-ξ) z) (fun ω => ofReal_exp_ne_zero _)
      (fun ω => ENNReal.ofReal_ne_top) ?_ hp0 (hCE P h hh 1 one_pos z) ?_
    · filter_upwards [hae] with ω hω
      obtain ⟨hlen, heq⟩ := hω
      have e : mkE (I ω) f.1 = mkE (L (h ω)).internal f.1 := by
        simp only [mkE, hI_def, internal_eq_chainInf_fun hlen (isOpen_annE _)]
      rw [e, sNorm_one, mul_one, mul_one, ← heq, neg_mul, ← inv_eq_ofReal_div_mul]
      exact mkE_le _ _
    · have hsplit : ∀ ω, ENNReal.ofReal (Real.exp (-ξ * sphereAvg (h ω) 1 z)) ^ (2 * p) =
          ENNReal.ofReal (Real.exp ((-(2 * p * ξ)) * sphereAvg (h ω) 1 0)) *
          ENNReal.ofReal (Real.exp ((-(2 * p * ξ)) * (sphereAvg (h ω) 1 z - sphereAvg (h ω) 1 0))) := by
        intro ω
        rw [ofReal_exp_rpow _ h2p.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      rw [lintegral_congr hsplit]
      refine (lintegral_mul_le_sqrt (hEm _ 0) ((Real.measurable_exp.comp
        (measurable_const.mul ((hmm z).sub (hmm 0)))).ennreal_ofReal.aemeasurable)).trans ?_
      have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((-(2 * p * ξ)) * sphereAvg (h ω) 1 0)) ^ (2 : ℝ) ∂P ≤ 1 + Λ := by
        refine le_trans (lintegral_mono fun ω => ?_) le_add_self
        rw [ofReal_exp_rpow _ (by norm_num)]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hm' : -(sphereAvg (h ω) 1 0) ≤ |sphereAvg (h ω) 1 0| := neg_le_abs _
        have hk : 0 ≤ 4 * p * ξ := by positivity
        calc 2 * (-(2 * p * ξ) * sphereAvg (h ω) 1 0) = 4 * p * ξ * (-(sphereAvg (h ω) 1 0)) := by ring
          _ ≤ 4 * p * ξ * |sphereAvg (h ω) 1 0| := mul_le_mul_of_nonneg_left hm' hk
      have h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((-(2 * p * ξ)) * (sphereAvg (h ω) 1 z - sphereAvg (h ω) 1 0))) ^
          (2 : ℝ) ∂P ≤ cG := by
        have hG := lintegral_exp_mul_le_of_hasGaussianLaw hGl hG0 hVar (-(4 * p * ξ))
        refine le_of_eq_of_le (lintegral_congr fun ω => ?_) hG
        rw [ofReal_exp_rpow _ (by norm_num)]
        congr 2; ring
      calc (∫⁻ ω, ENNReal.ofReal (Real.exp ((-(2 * p * ξ)) * sphereAvg (h ω) 1 0)) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
            (∫⁻ ω, ENNReal.ofReal (Real.exp ((-(2 * p * ξ)) *
              (sphereAvg (h ω) 1 z - sphereAvg (h ω) 1 0))) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)
          ≤ (1 + Λ) ^ (1 / 2 : ℝ) * cG ^ (1 / 2 : ℝ) :=
            mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num)) (ENNReal.rpow_le_rpow h2 (by norm_num))
        _ ≤ (1 + Λ) * cG := mul_le_mul' (one_add_rpow_le (by norm_num))
            ((ENNReal.rpow_le_rpow_of_exponent_le hcG1 (by norm_num)).trans_eq (ENNReal.rpow_one _))
        _ = cG * (1 + Λ) := mul_comm _ _
  have mpow : ∀ {g : Ω → ℝ≥0∞}, Measurable g → Measurable fun ω => g ω ^ p := fun hg => hg.pow_const p
  have h1Λ : (1 : ℝ≥0∞) ≤ 1 * (1 + Λ) := by rw [one_mul]; exact le_self_add
  calc ∫⁻ ω, markOf (L (h ω)) ^ p ∂P ≤ ∫⁻ ω, (1 + mkA (I ω) ^ p + 2 ^ (2 * p) * (mkB2 (I ω) ^ p + mkC2 (I ω) ^ p) +
        2 ^ (2 * p) * (mkB1 (I ω) ^ p + mkC1 (I ω) ^ p) + ∑ f : coverF d, mkE (I ω) f.1 ^ p) ∂P :=
        lintegral_mono fun ω => markRaw_rpow_le (I ω) hp
    _ = 1 + ∫⁻ ω, mkA (I ω) ^ p ∂P + 2 ^ (2 * p) * (∫⁻ ω, mkB2 (I ω) ^ p ∂P + ∫⁻ ω, mkC2 (I ω) ^ p ∂P) +
        2 ^ (2 * p) * (∫⁻ ω, mkB1 (I ω) ^ p ∂P + ∫⁻ ω, mkC1 (I ω) ^ p ∂P) +
        ∑ f : coverF d, ∫⁻ ω, mkE (I ω) f.1 ^ p ∂P := by
      have mS : Measurable fun ω => ∑ f : coverF d, mkE (I ω) f.1 ^ p :=
        Finset.measurable_sum _ fun f _ => mpow (mE f.1)
      have m1 : Measurable fun ω => 2 ^ (2 * p) * (mkB1 (I ω) ^ p + mkC1 (I ω) ^ p) :=
        ((mpow mB1).add (mpow mC1)).const_mul _
      have m2 : Measurable fun ω => 2 ^ (2 * p) * (mkB2 (I ω) ^ p + mkC2 (I ω) ^ p) :=
        ((mpow mB2).add (mpow mC2)).const_mul _
      have m3 : Measurable fun ω => mkA (I ω) ^ p := mpow mA
      have m4 : Measurable fun ω => mkB2 (I ω) ^ p + mkC2 (I ω) ^ p := (mpow mB2).add (mpow mC2)
      have m5 : Measurable fun ω => mkB1 (I ω) ^ p + mkC1 (I ω) ^ p := (mpow mB1).add (mpow mC1)
      have m6 : Measurable fun ω => mkC2 (I ω) ^ p := mpow mC2
      have m7 : Measurable fun ω => mkC1 (I ω) ^ p := mpow mC1
      rw [lintegral_add_right _ mS, lintegral_add_right _ m1, lintegral_add_right _ m2, lintegral_add_right _ m3,
        lintegral_const, measure_univ, mul_one, lintegral_const_mul _ m4, lintegral_const_mul _ m5,
        lintegral_add_right _ m6, lintegral_add_right _ m7, lintegral_finsetSum _ fun f _ => mpow (mE f.1)]
    _ ≤ 1 * (1 + Λ) + ENNReal.ofReal CA ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ) * (1 + Λ) +
        2 ^ (2 * p) * (ENNReal.ofReal CB2 ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ) * (1 + Λ) +
          ENNReal.ofReal CC2 ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ) * (1 + Λ)) +
        2 ^ (2 * p) * (ENNReal.ofReal CB1 ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ) * (1 + Λ) +
          ENNReal.ofReal CC1 ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ) * (1 + Λ)) +
        ∑ f : coverF d, ENNReal.ofReal CE ^ (1 / 2 : ℝ) * cG ^ (1 / 2 : ℝ) * (1 + Λ) :=
        add_le_add (add_le_add (add_le_add (add_le_add h1Λ bA) (mul_le_mul_right (add_le_add bB2 bC2) _))
          (mul_le_mul_right (add_le_add bB1 bC1) _)) (Finset.sum_le_sum fun f _ => bE f)
    _ = C * (1 + Λ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hC]
        ring

end ConformalDimension.Marks
