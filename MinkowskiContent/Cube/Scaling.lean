import MinkowskiContent.Cube.Local
import MinkowskiContent.Field.MetricScaling

/-!
# Cube assembly (packet MA-6): the scaling identity (13.4) (blueprint A §A13.4)

For `t ≥ 0`, `r = e^{-t}` and a fixed `x`, almost surely, for every `T`:

  `χ̄_{e^{-ξT}}(x + r[0,1]^d; D_X) = φ_ρ(Q t − X_t(x) − T, g_{t,x}, Z_{t,x})`,

`Z_{t,x} = markMap(X'_{t,x})` (`ae_chiBar_eq_phiRho`). Deterministic core (`chiBar_affine_eq`): if
`D_1 = e^{ξ f}·D_0`, `D_0(r·+x) = c_Q D_k` and `D_2 = e^{ξ g}·D_k` with `f(r z + x) = c₀ + g(z)` on the profile ball,
then the internal metrics of the image triples satisfy `D_1^{x + rU}(x + r·, x + r·) = c_Q e^{ξ c₀} D_2^U`, so all
internal counts (and smoothed counts, and characteristics) of the image cubes at radius `ε` equal those of the unit
cubes at radius `ε / (c_Q e^{ξ c₀})`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Cube

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Profile (PBall extendP extendP_apply prof)
open MinkowskiContent.Field (fieldX fineX fineShift coarseC)
open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

/-! ## Affine images of cubes -/

theorem affine_apply {r : ℝ} (u x : Rd d) (i : Fin d) : (r • u + x) i = r * u i + x i := by
  simp

theorem image_affine_openCube {r : ℝ} (hr : 0 < r) (x : Rd d) (b : Fin d → ℝ) (c : ℝ) :
    (fun u : Rd d => r • u + x) '' openCube b c = openCube (fun i => r * b i + x i) (r * c) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    obtain ⟨h1, h2⟩ := hu i
    rw [affine_apply]
    constructor <;> nlinarith
  · intro hy
    refine ⟨r⁻¹ • (y - x), fun i => ?_, by simp only [smul_inv_smul₀ hr.ne', sub_add_cancel]⟩
    obtain ⟨h1, h2⟩ := hy i
    have e : (r⁻¹ • (y - x)) i = (y i - x i) / r := by simp [div_eq_inv_mul]
    rw [e, lt_div_iff₀ hr, div_lt_iff₀ hr]
    constructor <;> linarith

theorem image_affine_cube {r : ℝ} (hr : 0 < r) (x : Rd d) (b : Fin d → ℝ) (c : ℝ) :
    (fun u : Rd d => r • u + x) '' cube b c = cube (fun i => r * b i + x i) (r * c) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    obtain ⟨h1, h2⟩ := hu i
    rw [affine_apply]
    constructor <;> nlinarith
  · intro hy
    refine ⟨r⁻¹ • (y - x), fun i => ?_, by simp only [smul_inv_smul₀ hr.ne', sub_add_cancel]⟩
    obtain ⟨h1, h2⟩ := hy i
    have e : (r⁻¹ • (y - x)) i = (y i - x i) / r := by simp [div_eq_inv_mul]
    rw [e, le_div_iff₀ hr, div_le_iff₀ hr]
    constructor <;> linarith

theorem image_affine_tripleCube {r : ℝ} (hr : 0 < r) (x : Rd d) (a : Fin d → ℝ) (s : ℝ) :
    (fun u : Rd d => r • u + x) '' tripleCube a s = tripleCube (fun i => r * a i + x i) (r * s) := by
  rw [tripleCube, tripleCube, image_affine_openCube hr]
  congr 1
  · funext i; ring
  · ring

/-! ## Equal internal metrics up to a factor give equal counts -/

theorem tcount_eq_of_internal_eq {D₁ D₂ : ContMetric d} {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) {c : ℝ}
    (hc : 0 < c) (h : ∀ u ∈ tripleCube a s, ∀ v ∈ tripleCube a s,
      D₁.internal (tripleCube a s) u v = ENNReal.ofReal c * D₂.internal (tripleCube a s) u v) (ε : ℝ) :
    tcount D₁ a s ε = tcount D₂ a s (ε / c) := by
  have hCU := Scale.cube_subset_tripleCube (a := a) hs
  refine le_antisymm (Coarse.internalCoverNum_le_of_internal_le hCU hc (fun u hu v hv => (h u hu v hv).le) ε) ?_
  have h2 := Coarse.internalCoverNum_le_of_internal_le (D₁ := D₂) (D₂ := D₁) hCU (inv_pos.2 hc)
    (fun u hu v hv => by
      rw [h u hu v hv, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hc).le, inv_mul_cancel₀ hc.ne',
        ENNReal.ofReal_one, one_mul]) (ε / c)
  rwa [div_inv_eq_mul, div_mul_cancel₀ _ hc.ne'] at h2

/-! ## The deterministic scaling identity -/

section Det

variable {ξ : ℝ} {D₀ D₁ Dk D₂ : ContMetric d} {f g : C(Rd d, ℝ)} {r cQ c₀ : ℝ}

theorem internal_affine_eq_of (hr : 0 < r) (x : Rd d) (hcQ : 0 < cQ)
    (hW₁ : ∀ y z, ENNReal.ofReal (D₁.1 (y, z)) = weylScale ξ f D₀ y z)
    (hA : D₀.affine r hr.ne' x = Dk.smul cQ hcQ)
    (hW₂ : ∀ y z, ENNReal.ofReal (D₂.1 (y, z)) = weylScale ξ g Dk y z)
    {U : Set (Rd d)} (hU : IsOpen U) (hfg : ∀ z ∈ U, f (r • z + x) = c₀ + g z) (u v : Rd d) :
    (D₁.affine r hr.ne' x).internal U u v =
      ENNReal.ofReal (cQ * Real.exp (ξ * c₀)) * D₂.internal U u v := by
  have hU' : IsOpen ((fun z => r • z + x) '' U) := Field.isOpen_image_affine hr.ne' x hU
  have hpre : ContMetric.affineMap r x ⁻¹' ((fun z => r • z + x) '' U) = U := by
    ext z
    simp only [mem_preimage, ContMetric.affineMap_apply, mem_image]
    constructor
    · rintro ⟨w, hw, hwz⟩
      have : w = z := by
        have := congrArg (fun y => r⁻¹ • (y - x)) hwz
        simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using this
      exact this ▸ hw
    · exact fun hz => ⟨z, hz, rfl⟩
  rw [ContMetric.internal_affine, ← weylScaleOn_eq_internal D₁ hW₁ hU']
  rw [← ContMetric.affineMap_apply r x u, ← ContMetric.affineMap_apply r x v, ← weylScaleOn_affine hr.ne' x D₀,
    hpre, hA, weylScaleOn_smul]
  rw [weylScaleOn_congr (η := ξ) (g := g + ContinuousMap.const (Rd d) c₀) fun z hz => by
    simp only [ContinuousMap.comp_apply, ContMetric.affineMap_apply, ContinuousMap.add_apply,
      ContinuousMap.const_apply, hfg z hz]
    ring]
  rw [weylScaleOn_add_const, weylScaleOn_eq_internal D₂ hW₂ hU, ← mul_assoc, ENNReal.ofReal_mul hcQ.le]

theorem tcount_affine_eq_of (hr : 0 < r) (x : Rd d) (hcQ : 0 < cQ)
    (hW₁ : ∀ y z, ENNReal.ofReal (D₁.1 (y, z)) = weylScale ξ f D₀ y z)
    (hA : D₀.affine r hr.ne' x = Dk.smul cQ hcQ)
    (hW₂ : ∀ y z, ENNReal.ofReal (D₂.1 (y, z)) = weylScale ξ g Dk y z)
    {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) (hfg : ∀ z ∈ tripleCube a s, f (r • z + x) = c₀ + g z) (ε : ℝ) :
    tcount D₁ (fun i => r * a i + x i) (r * s) ε = tcount D₂ a s (ε / (cQ * Real.exp (ξ * c₀))) := by
  have e1 : tcount D₁ (fun i => r * a i + x i) (r * s) ε = tcount (D₁.affine r hr.ne' x) a s ε := by
    rw [tcount, tcount, Coarse.internalCoverNum_affine, image_affine_tripleCube hr, image_affine_cube hr]
  rw [e1]
  exact tcount_eq_of_internal_eq hs (by positivity) (fun u _ v _ =>
    internal_affine_eq_of hr x hcQ hW₁ hA hW₂ (Scale.isOpen_tripleCube a s) hfg u v) ε

theorem scount_affine_eq_of (ρ : ℝ → ℝ) (hr : 0 < r) (x : Rd d) (hcQ : 0 < cQ)
    (hW₁ : ∀ y z, ENNReal.ofReal (D₁.1 (y, z)) = weylScale ξ f D₀ y z)
    (hA : D₀.affine r hr.ne' x = Dk.smul cQ hcQ)
    (hW₂ : ∀ y z, ENNReal.ofReal (D₂.1 (y, z)) = weylScale ξ g Dk y z)
    {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) (hfg : ∀ z ∈ tripleCube a s, f (r • z + x) = c₀ + g z) (ε : ℝ) :
    scount ρ D₁ (fun i => r * a i + x i) (r * s) ε = scount ρ D₂ a s (ε / (cQ * Real.exp (ξ * c₀))) := by
  unfold scount
  refine lintegral_congr fun v => ?_
  rw [tcount_affine_eq_of hr x hcQ hW₁ hA hW₂ hs hfg, mul_div_assoc]

/-- **(13.4), deterministic form**: `χ̄_ε(x + r[0,1]^d; D₁) = χ̄_{ε/λ}([0,1]^d; D₂)`, `λ = c_Q e^{ξ c₀}`. -/
theorem chiBar_affine_eq (ρ : ℝ → ℝ) {m : ℕ} (hm : 0 < m) (hr : 0 < r) (x : Rd d) (hcQ : 0 < cQ)
    (hW₁ : ∀ y z, ENNReal.ofReal (D₁.1 (y, z)) = weylScale ξ f D₀ y z)
    (hA : D₀.affine r hr.ne' x = Dk.smul cQ hcQ)
    (hW₂ : ∀ y z, ENNReal.ofReal (D₂.1 (y, z)) = weylScale ξ g Dk y z)
    (hfg : ∀ z ∈ ball (0 : Rd d) (profR d), f (r • z + x) = c₀ + g z) (ε : ℝ) :
    chiBar ρ m D₁ (fun i => x i) r ε = chiBar ρ m D₂ 0 1 (ε / (cQ * Real.exp (ξ * c₀))) := by
  have hpar := scount_affine_eq_of ρ hr x hcQ hW₁ hA hW₂ (a := 0) one_pos
    (fun z hz => hfg z (tripleCube_ucorner_subset hm none hz)) ε
  simp only [Pi.zero_apply, mul_zero, zero_add, mul_one] at hpar
  unfold chiBar vbar
  rw [hpar]
  congr 1
  refine Finset.sum_congr rfl fun κ hκ => ?_
  have hch := scount_affine_eq_of ρ hr x hcQ hW₁ hA hW₂ (a := descCorner 0 1 m 1 κ) (s := 1 / (m : ℝ) ^ 1)
    (by positivity) (fun z hz => hfg z (tripleCube_ucorner_subset hm (some ⟨κ, hκ⟩) hz)) ε
  have e1 : (fun i => r * descCorner 0 1 m 1 κ i + x i) = descCorner (fun i => x i) r m 1 κ := by
    funext i; simp only [descCorner, Pi.zero_apply, zero_add]; ring
  have e2 : r * (1 / (m : ℝ) ^ 1) = r / (m : ℝ) ^ 1 := by ring
  rw [e1, e2] at hch
  rw [hch]

end Det

/-! ## The probabilistic scaling identity -/

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **(13.4)**: for fixed `t ≥ 0` and `x`, a.s., for every `T`,
`χ̄_{e^{-ξT}}(x + e^{-t}[0,1]^d; D_X) = φ_ρ(Q t − X_t(x) − T, g_{t,x}, markMap(X'_{t,x}))`. -/
theorem ae_chiBar_eq_phiRho (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {ρ : ℝ → ℝ} {vl vu : ℝ}
    (hρ : IsRadDensity ρ vl vu) {m : ℕ} (hm : 0 < m) (t : ℝ) (x : Rd d) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, chiBar ρ m (D (fieldX P W ω)) (fun i => x i) (Real.exp (-t)) (Real.exp (-(ξ * T))) =
      phiRho ξ m (Q * t - bandField P W t x ω - T) (prof P W (profR d) t x ω)
        (markMap D ρ m (fineShift P W t x ω)) := by
  have := hW.isProbabilityMeasure
  filter_upwards [Field.ae_weylScale_fineX hD hW t, Field.ae_affine_fineX_eq hD hW t x,
    ae_isGoodField hD P (Field.isLGFPlusCont_fineShift hW t x)] with ω hW₁ hA hgood T
  rw [phiRho_markMap hρ hm hgood]
  have hW₁' : ∀ y z, ENNReal.ofReal ((D (fieldX P W ω)).1 (y, z)) =
      weylScale ξ (coarseC P W t ω) (D (fineX P W t ω)) y z := fun y z => by
    have := hW₁ 0 y z
    rw [add_zero, addFun_zero] at this
    exact this.symm
  have hW₂ : ∀ y z, ENNReal.ofReal ((D (addFun (fineShift P W t x ω) (extendP profR_pos
      (prof P W (profR d) t x ω)))).1 (y, z)) = weylScale ξ (extendP profR_pos (prof P W (profR d) t x ω))
        (D (fineShift P W t x ω)) y z := fun y z => (hgood.weyl _ y z).symm
  have hfg : ∀ z ∈ ball (0 : Rd d) (profR d), coarseC P W t ω (Real.exp (-t) • z + x) =
      bandField P W t x ω + extendP profR_pos (prof P W (profR d) t x ω) z := fun z hz => by
    have e := extendP_apply profR_pos (prof P W (profR d) t x ω) ⟨z, ball_subset_closedBall hz⟩
    simp only at e
    rw [e, Field.coarseC_apply, Profile.prof_apply, add_comm (Real.exp (-t) • z) x]
    ring
  rw [chiBar_affine_eq ρ hm (Real.exp_pos (-t)) x (Real.exp_pos _) hW₁' hA hW₂ hfg]
  congr 1
  rw [← Real.exp_add, ← Real.exp_sub]
  congr 1
  ring

end MinkowskiContent.Cube
