import GMCTilings.Normalizer.Compare
import GMCTilings.Normalizer.Prop42
import GMCTilings.GMC.Insert

/-!
# Lemma 4.G: the field at the zoom

`gZ α z g = g - α log|· - z|` is `G_z`, and `g + α C(z,·) = G_z + f_z` (`add_insF_eq`), with `f_z = fZ d α z` continuous.

(D1) and (D2) give, deterministically, the measures of `𝔊 = G_z(z + r·) + Q log r + y` and those of `H^z` pushed forward by `T`. When `y = b + f_z(z)` and `f_z` varies by at most `ε` on `T⁻¹ B̄(0,R)`,
the two pairs of measures are comparable with ratios `e^{±γε}`, `e^{αε}` (`zoom_le`, `le_zoom`, `zoomMass_le`). This replaces the blueprint's identity `h_{m,z} = 𝔊 + e_m`, at the level of measures.

`rootFz` is the integrand of (4.f). `rootW_zoom_le` is the comparison that replaces Steps 2 and 3 of T3's Proposition 4.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings.Normalizer

open HigherDimLQGMetric BouRabeeGwynne GMCTilings.Voronoi GMCTilings.Poisson
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `f_z = α g(z,·)`. -/
noncomputable def fZ (d : ℕ) (α : ℝ) (z y : Euc d) : ℝ := α * (kappaSphere d - sphPot d z - sphPot d y)

/-- `G_z = H - α log|· - z|`. -/
noncomputable def gZ (α : ℝ) (z : Euc d) (g : DistRd d) : DistRd d := g + distOfFun (logIns α z)

lemma continuous_fZ (hd : 2 ≤ d) (α : ℝ) (z : Euc d) : Continuous (fZ d α z) := by
  have := continuous_sphPot (d := d) hd
  unfold fZ
  fun_prop

lemma integrable_test_mul {f : Rd d → ℝ} (hf : LocallyIntegrable f) (φ : TestRd d) : Integrable fun y => φ y * f y := by
  have := hf.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  simpa [smul_eq_mul] using this

/-- `distOfFun` is additive on locally integrable functions. -/
lemma distOfFun_add' {f g : Rd d → ℝ} (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) :
    distOfFun (fun y => f y + g y) = distOfFun f + distOfFun g := by
  ext φ
  have hfg : LocallyIntegrable fun y => f y + g y := hf.add hg
  rw [add_apply, distOfFun_apply hfg, distOfFun_apply hf, distOfFun_apply hg, ← integral_add (integrable_test_mul hf φ) (integrable_test_mul hg φ)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [mul_add]

/-- `H^z = G_z + f_z`. -/
theorem add_insF_eq (hd : 2 ≤ d) (α : ℝ) (z : Euc d) (g : DistRd d) : g + insF α z = gZ α z g + distOfFun (fZ d α z) := by
  have hd1 : 1 ≤ d := by omega
  have h1 := locallyIntegrable_logIns hd1 α z
  have h2 : LocallyIntegrable (fZ d α z) := (continuous_fZ hd α z).locallyIntegrable
  have e : insFun d α z = fun y => logIns α z y + fZ d α z y := by
    funext y
    simp only [insFun, covKer, logIns, fZ, norm_sub_rev z y]
    ring
  unfold insF gZ
  rw [add_assoc, e, distOfFun_add' h1 h2]

lemma measurable_gZ (α : ℝ) (z : Euc d) : Measurable (gZ α z : DistRd d → DistRd d) :=
  measurable_add_distOfFun measurable_id _

/-- (D2) for a continuous addition, everywhere. -/
theorem gmc_add_continuous {β : ℝ} {G : DistRd d} (hG : IsGMCLimit β G (gmc β G)) {f : Rd d → ℝ} (hf : Continuous f) :
    gmc β (G + distOfFun f) = (gmc β G).withDensity fun x => ENNReal.ofReal (Real.exp (β * f x)) := by
  have h := (hG.isGMCLimitOn univ).addFun isOpen_univ hf.measurable hf.locallyIntegrable hf.continuousOn
  exact gmc_eq_of_isGMCLimit (isGMCLimit_of_isGMCLimitOn_univ h)

/-- (D1), as a formula for `gmc`. -/
theorem gmc_coneMove_eq {β Q : ℝ} (z : Euc d) {r : ℝ} (hr : 0 < r) (y : ℝ) {G : DistRd d} (hG : ∃ μ, IsGMCLimit β G μ) :
    gmc β (coneMove Q z r y G) = ENNReal.ofReal (Real.exp (β * y) * r ^ (β * Q - β ^ 2 / 2 - d)) • (gmc β G).map (simT r z) :=
  gmc_eq_of_isGMCLimit (isGMCLimit_coneMove z hr y G hG)

/-! ### Bounds on the density -/

lemma lintegral_exp_le {ν : Measure (Euc d)} {S : Set (Euc d)} (hS : MeasurableSet S) {f : Euc d → ℝ} {β c ε : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ u ∈ S, |f u - c| ≤ ε) :
    ∫⁻ u in S, ENNReal.ofReal (Real.exp (β * f u)) ∂ν ≤ ENNReal.ofReal (Real.exp (β * c + β * ε)) * ν S := by
  rw [← setLIntegral_const]
  refine setLIntegral_mono' hS fun u hu => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := (abs_le.1 (hf u hu)).2
  nlinarith

lemma le_lintegral_exp {ν : Measure (Euc d)} {S : Set (Euc d)} (hS : MeasurableSet S) {f : Euc d → ℝ} {β c ε : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ u ∈ S, |f u - c| ≤ ε) :
    ENNReal.ofReal (Real.exp (β * c - β * ε)) * ν S ≤ ∫⁻ u in S, ENNReal.ofReal (Real.exp (β * f u)) ∂ν := by
  rw [← setLIntegral_const]
  refine setLIntegral_mono' hS fun u hu => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := (abs_le.1 (hf u hu)).1
  nlinarith

/-! ### The measures -/

section Zoom

variable {γ : ℝ} (hγ : InRange d γ)

/-- The integrand of (4.f): the truncated ratio at `z` under `PPP(m M)`, at the field `g`. -/
noncomputable def rootFz (d : ℕ) (γ m : ℝ) (A : ℝ≥0∞) (g : DistRd d) (z : Euc d) : ℝ≥0∞ :=
  ∫⁻ N, min A (ENNReal.ofReal (m ^ (-theta d γ)) * rootSum (D0 d) N (gmc (alpha d γ) g) z) ∂pppLaw (lamM γ m g)

include hγ

/-- The intensity at the zoom, against the chaos of `𝔊`. -/
theorem zoomMeasures {r b R ε : ℝ} {z : Euc d} {G : DistRd d} (hr : 0 < r)
    (hG : ∃ μ, IsGMCLimit γ G μ) (hBD : ∀ u, simT r z u ∈ closedBall (0 : Euc d) R → u ∈ D0 d)
    (hBf : ∀ u, simT r z u ∈ closedBall (0 : Euc d) R → |fZ d (alpha d γ) z u - fZ d (alpha d γ) z z| ≤ ε) :
    ENNReal.ofReal (Real.exp (-(γ * ε))) • (gmc γ (coneMove (coupling d γ) z r (b + fZ d (alpha d γ) z z) G)).restrict (closedBall 0 R) ≤
        ((lamM γ (Real.exp (γ * b)) (G + distOfFun (fZ d (alpha d γ) z))).map (simT r z)).restrict (closedBall 0 R) ∧
      ((lamM γ (Real.exp (γ * b)) (G + distOfFun (fZ d (alpha d γ) z))).map (simT r z)).restrict (closedBall 0 R) ≤
        ENNReal.ofReal (Real.exp (γ * ε)) • (gmc γ (coneMove (coupling d γ) z r (b + fZ d (alpha d γ) z z) G)).restrict (closedBall 0 R) := by
  have hd2 : 2 ≤ d := by have := hγ.three_le; omega
  have hγ0 := hγ.pos
  have hm := measurable_simT (d := d) r z
  have hGl := gmc_isGMCLimit hG
  set f := fZ d (alpha d γ) z with hf
  have hfc := continuous_fZ hd2 (alpha d γ) z
  set c := f z with hc
  rw [gmc_coneMove_eq z hr _ hG]
  have hexp0 : γ * coupling d γ - γ ^ 2 / 2 - (d : ℝ) = 0 := by rw [hγ.gamma_identity]; ring
  rw [hexp0, Real.rpow_zero, mul_one]
  have hBm : MeasurableSet (closedBall (0 : Euc d) R) := measurableSet_closedBall
  have hval : ∀ A : Set (Euc d), MeasurableSet A → ((lamM γ (Real.exp (γ * b)) (G + distOfFun f)).map (simT r z)).restrict (closedBall 0 R) A =
      ENNReal.ofReal (Real.exp (γ * b)) * ∫⁻ u in simT r z ⁻¹' (A ∩ closedBall 0 R), ENNReal.ofReal (Real.exp (γ * f u)) ∂gmc γ G := by
    intro A hA
    have hS : MeasurableSet (simT r z ⁻¹' (A ∩ closedBall 0 R)) := hm (hA.inter hBm)
    rw [Measure.restrict_apply hA, Measure.map_apply hm (hA.inter hBm), lamM, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS,
      inter_eq_left.2 (fun u hu => hBD u hu.2), gmc_add_continuous hGl hfc, withDensity_apply _ hS]
  have hval2 : ∀ A : Set (Euc d), MeasurableSet A → (ENNReal.ofReal (Real.exp (γ * (b + c))) • (gmc γ G).map (simT r z)).restrict (closedBall 0 R) A =
      ENNReal.ofReal (Real.exp (γ * (b + c))) * gmc γ G (simT r z ⁻¹' (A ∩ closedBall 0 R)) := by
    intro A hA
    rw [Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul, Measure.map_apply hm (hA.inter hBm)]
  have hexpadd : ∀ {e : ℝ}, Real.exp (γ * b) * Real.exp (γ * c + e) = Real.exp (γ * (b + c)) * Real.exp e := fun {e} => by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  constructor
  · refine Measure.le_iff.2 fun A hA => ?_
    rw [hval A hA, Measure.smul_apply, smul_eq_mul, hval2 A hA]
    have hS : MeasurableSet (simT r z ⁻¹' (A ∩ closedBall 0 R)) := hm (hA.inter hBm)
    have h1 := le_lintegral_exp (ν := gmc γ G) hS (f := f) (β := γ) (c := c) (ε := ε) hγ0.le (fun u hu => hBf u hu.2)
    calc _ = ENNReal.ofReal (Real.exp (γ * b)) * (ENNReal.ofReal (Real.exp (γ * c - γ * ε)) * gmc γ G (simT r z ⁻¹' (A ∩ closedBall 0 R))) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, sub_eq_add_neg, hexpadd, mul_comm (Real.exp (-(γ * ε)))]
      _ ≤ _ := by gcongr
  · refine Measure.le_iff.2 fun A hA => ?_
    rw [hval A hA, Measure.smul_apply, smul_eq_mul, hval2 A hA]
    have hS : MeasurableSet (simT r z ⁻¹' (A ∩ closedBall 0 R)) := hm (hA.inter hBm)
    have h1 := lintegral_exp_le (ν := gmc γ G) hS (f := f) (β := γ) (c := c) (ε := ε) hγ0.le (fun u hu => hBf u hu.2)
    calc _ ≤ ENNReal.ofReal (Real.exp (γ * b)) * (ENNReal.ofReal (Real.exp (γ * c + γ * ε)) * gmc γ G (simT r z ⁻¹' (A ∩ closedBall 0 R))) := by gcongr
      _ = _ := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, hexpadd, mul_comm (Real.exp (γ * ε))]

/-- The mass at the zoom, against the chaos of `𝔊`. -/
theorem zoomMass_le {r b R ε : ℝ} {z : Euc d} {G : DistRd d} (hr : 0 < r)
    (hG : ∃ μ, IsGMCLimit (alpha d γ) G μ)
    (hBf : ∀ u, simT r z u ∈ closedBall (0 : Euc d) R → |fZ d (alpha d γ) z u - fZ d (alpha d γ) z z| ≤ ε) :
    (ENNReal.ofReal (Real.exp (γ * b) ^ theta d γ * r ^ (2 - (d : ℝ))) • (gmc (alpha d γ) (G + distOfFun (fZ d (alpha d γ) z))).map (simT r z)).restrict (closedBall 0 R) ≤
      ENNReal.ofReal (Real.exp (alpha d γ * ε)) • (gmc (alpha d γ) (coneMove (coupling d γ) z r (b + fZ d (alpha d γ) z z) G)).restrict (closedBall 0 R) := by
  have hd2 : 2 ≤ d := by have := hγ.three_le; omega
  have hα0 := hγ.alpha_pos
  have hγ0 := hγ.pos
  have hm := measurable_simT (d := d) r z
  have hGl := gmc_isGMCLimit hG
  set α := alpha d γ with hα
  set f := fZ d α z with hf
  have hfc := continuous_fZ hd2 α z
  set c := f z with hc
  rw [gmc_coneMove_eq z hr _ hG]
  have hexp2 : α * coupling d γ - α ^ 2 / 2 - (d : ℝ) = 2 - d := by rw [hγ.alpha_identity]
  rw [hexp2]
  have hBm : MeasurableSet (closedBall (0 : Euc d) R) := measurableSet_closedBall
  have hpow : Real.exp (γ * b) ^ theta d γ = Real.exp (α * b) := by
    rw [← Real.exp_mul]
    congr 1
    have : theta d γ * γ = α := by
      have hne := hγ0.ne'
      rw [hα]
      unfold theta
      field_simp
    calc γ * b * theta d γ = (theta d γ * γ) * b := by ring
      _ = _ := by rw [this]
  rw [hpow]
  have hrp : 0 < r ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos hr _
  refine Measure.le_iff.2 fun A hA => ?_
  have hS : MeasurableSet (simT r z ⁻¹' (A ∩ closedBall 0 R)) := hm (hA.inter hBm)
  rw [Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul, Measure.map_apply hm (hA.inter hBm), gmc_add_continuous hGl hfc, withDensity_apply _ hS,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul, Measure.map_apply hm (hA.inter hBm)]
  have h1 := lintegral_exp_le (ν := gmc α G) hS (f := f) (β := α) (c := c) (ε := ε) hα0.le (fun u hu => hBf u hu.2)
  calc _ ≤ ENNReal.ofReal (Real.exp (α * b) * r ^ (2 - (d : ℝ))) * (ENNReal.ofReal (Real.exp (α * c + α * ε)) * gmc α G (simT r z ⁻¹' (A ∩ closedBall 0 R))) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 2
        have e : Real.exp (α * c + α * ε) = Real.exp (α * ε) * Real.exp (α * c) := by rw [← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (α * (b + c)) = Real.exp (α * b) * Real.exp (α * c) := by rw [← Real.exp_add]; congr 1; ring
        rw [e, e2]
        ring

end Zoom

end GMCTilings.Normalizer
