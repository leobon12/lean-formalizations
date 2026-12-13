import SmallParameterAllDim.F.SegPairing.Moment
import SmallParameterAllDim.Covariance.OrthogonalHigh
import SmallParameterAllDim.Frozen.F.Defs.SegLenPairing
import LQGMetric.Field.CircleAvgAffine

/-!
# G's facts about F's segment pairing (packet PG-SPX of PLAN-G)

PLAN-G §3, PG-SPX, after coordination C1 of PLAN-F (the Gaussian law and covariance of the pairing live in F's
pairing chain): the two extra facts G uses about F's frozen `SmallParameterAllDim.segPairing` /
`segLenPairing` (`H_{xy} = ⟨h, μ_[x,y]⟩`, `L_{xy} = |x - y| H_{xy}`).

* **Adding a continuous function** (G (1.1)(ii) applied to pairings; the Cameron–Martin shift of `H` in F §8):
  `segPairing_addFun_of_tendsto` (deterministic: wherever the defining limit of `h` exists,
  `H_{xy}(h + f) = H_{xy}(h) + ∫ f dμ_[x,y]`, and the defining sequence of `h + f` converges), and
  `segPairing_addFun` (for every pinned LGF: almost surely, simultaneously for every continuous `f` and every
  pair, the identity for `H` off the diagonal and for `L` everywhere, and continuity of `L(h + f)`).
* **Similarity covariance of the pairing** (the identity used in G Lemma 4.4 together with G (1.1)(iii)):
  `segPairing_simField`: for every pinned LGF `h`, fixed `z`, `r > 0` and orthogonal `O`, almost surely,
  simultaneously for all `x, y`,
  `H_{z + rOx, z + rOy}(h) = h_r(z) + H_{xy}(h^{z,r,O})` (`x ≠ y`) and
  `L_{z + rOx, z + rOy}(h) = r (|x - y| h_r(z) + L_{xy}(h^{z,r,O}))`,
  where `h^{z,r,O} = SmallParameterAllDim.simField z r O h` (PR-ROT3; it is again pinned: `map_simField`).

**Named hypothesis.** F's companion target `segPairing_spec` (frozen anchor
`SmallParameterAllDim/Frozen/F/SegPairingSpec.lean`, provider being proved by PG-SP) is taken as the hypothesis
`hS : SegPairingSpecStmt`, a `Prop` whose body is the frozen statement word for word; once the anchor is sealed,
`SmallParameterAllDim.segPairing_spec` (or the provider `SmallParameterAllDim.Provider.F.segPairing_spec`) is a term
of `SegPairingSpecStmt` by definitional unfolding (checked: `example : SegPairingSpecStmt :=
SmallParameterAllDim.segPairing_spec` compiles).

**Route of the similarity identity.** For a general distribution the identity is false (the defining limit uses the
dyadic mollification scales `2^{-n}`, and the rescaled field sees the scales `r 2^{-n}`), so it is proved almost
surely, as HigherDimLQGMetric's `IsWholeSpaceLGF.ae_sphereAvg_affineComp` for sphere averages:
the `n`-th mollified pairing of `h^{z,r,O}` on `[x, y]` is exactly `⟨h, segMol (r 2^{-n}) x' y'⟩ - h_r(z)`
(`x' = z + rOx`, `y' = z + rOy`; `integral_simField_bumpTest`: radial bumps, rotated segment measures, `addConst`,
and the affine image of PG-SP's `segMol`), the one of `h` on `[x', y']` is `⟨h, segMol 2^{-n} x' y'⟩`, and their
difference has second moment `≤ C |r - 1| 2^{-n} / |y' - x'|` (PG-SP's `sq_mol` and transport bound
`exists_abs_logCov_segLaw_le`), hence tends to `0` a.s. (Borel–Cantelli); both sequences converge a.s. by the named
hypothesis (applied to `h` and to `h^{z,r,O}`). All pairs at once: both sides of the `L` identity are a.s. continuous
in `(x, y)` (the named hypothesis again), and they agree on a countable dense set of pairs.

Reuse: PG-SP's `F/SegPairing/{Bump,Law,Moment}.lean` (`segMol`, `segMol_two_pow_inv`, `apply_segBump`,
`segMol_apply`, `segMeasure_eq_map_I`, `integral_segMeasure_eq_I`, `integrable_I_of_continuous`, `norm_smul_I_le`,
`sq_mol`, `exists_abs_logCov_segLaw_le`, `segCpl`); HigherDimLQGMetric (`continuous_apply_bumpTest`,
`tendsto_ofCont_bumpTest`, `abs_ofCont_bumpTest_le`, `addConst_apply`, `integral_bumpTest`,
`affineComp_apply_eq_apply_smul`, `testAffinePull_apply`, `radialProfile_eq_of_norm_eq`, `normLGFLaw_spec`);
HigherDimLQGContinuity (`rotDistRd`, `testRotPull`); LQGMetric (`CircleAvg.ae_tendsto_zero_of_sq_le`); PR-ROT3
(`simField`, `measurable_simField`, `map_simField`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal unitInterval

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Upper (segMeasure)
open SmallParameterAllDim.F.SegPair

/-! ### The named hypothesis -/

/-- **The frozen statement of F's companion target `segPairing_spec`** (word for word the statement of
`SmallParameterAllDim/Frozen/F/SegPairingSpec.lean`), used as a named hypothesis until its provider (PG-SP)
is sealed. -/
def SegPairingSpecStmt : Prop :=
    ∀ d : ℕ, 2 ≤ d →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsNormalizedLGF h P →
      (∀ᵐ ω ∂P, Continuous (fun p : Rd d × Rd d => segLenPairing (h ω) p.1 p.2) ∧
        ∀ x y : Rd d, x ≠ y →
          Tendsto (fun n : ℕ => ∫ z, h ω (bumpTest n z) ∂(HigherDimLFPP.Upper.segMeasure x y)) atTop
            (𝓝 (segPairing (h ω) x y))) ∧
      ∀ x y : Rd d, x ≠ y →
        Tendsto (fun n : ℕ => eLpNorm (fun ω => (∫ z, h ω (bumpTest n z)
            ∂(HigherDimLFPP.Upper.segMeasure x y)) - segPairing (h ω) x y) 2 P) atTop (𝓝 0)

variable {d : ℕ}

/-! ### Elementary facts on segment measures and mollified pairings -/

theorem integrable_apply_bumpTest_segMeasure (g : DistRd d) (n : ℕ) (x y : Rd d) :
    Integrable (fun w => g (bumpTest n w)) (segMeasure x y) := by
  rw [segMeasure_eq_map_I]
  exact (integrable_map_measure (continuous_apply_bumpTest g n).aestronglyMeasurable
    (continuous_segPt x y).measurable.aemeasurable).2
    (integrable_I_of_continuous ((continuous_apply_bumpTest g n).comp (continuous_segPt x y)))

/-- `(x, y) ↦ ∫ f dμ_[x,y]` is continuous for continuous `f`. -/
theorem continuous_integral_segMeasure_of_continuous {f : Rd d → ℝ} (hf : Continuous f) :
    Continuous fun p : Rd d × Rd d => ∫ w, f w ∂(segMeasure p.1 p.2) := by
  have e : (fun p : Rd d × Rd d => ∫ w, f w ∂(segMeasure p.1 p.2)) =
      fun p => ∫ t in (univ : Set I), f (p.1 + (t : ℝ) • (p.2 - p.1)) := by
    funext p
    rw [Measure.restrict_univ, integral_segMeasure_eq_I hf]
  rw [e]
  refine continuous_parametric_integral_of_continuous ?_ isCompact_univ
  exact hf.comp (continuous_fst.fst.add
    ((continuous_subtype_val.comp continuous_snd).smul (continuous_fst.snd.sub continuous_fst.fst)))

/-- For continuous `f`, the mollified segment pairings of `f` converge to `∫ f dμ_[x,y]`. -/
theorem tendsto_integral_ofCont_bumpTest (f : C(Rd d, ℝ)) (x y : Rd d) :
    Tendsto (fun n : ℕ => ∫ w, ofCont f (bumpTest n w) ∂(segMeasure x y)) atTop
      (𝓝 (∫ w, f w ∂(segMeasure x y))) := by
  simp_rw [integral_segMeasure_eq_I (continuous_apply_bumpTest (ofCont f) _),
    integral_segMeasure_eq_I f.continuous]
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (‖y - x‖ + 1)).exists_bound_of_continuousOn
    f.continuous.continuousOn
  have hM' : ∀ t : I, ∀ w ∈ closedBall (x + (t : ℝ) • (y - x)) 1, |f w| ≤ M := by
    intro t w hw
    have := hM w ?_
    · simpa [Real.norm_eq_abs] using this
    rw [mem_closedBall] at hw ⊢
    have h2 : dist (x + (t : ℝ) • (y - x)) x ≤ ‖y - x‖ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact norm_smul_I_le t (y - x)
    linarith [dist_triangle w (x + (t : ℝ) • (y - x)) x]
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => ((continuous_apply_bumpTest (ofCont f) n).comp
      (continuous_segPt x y)).aestronglyMeasurable)
    (integrable_const M) (fun n => Eventually.of_forall fun t => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact abs_ofCont_bumpTest_le f n (hM' t)
  · exact Eventually.of_forall fun t => tendsto_ofCont_bumpTest f _

theorem integral_addFun_bumpTest (h : DistRd d) (f : C(Rd d, ℝ)) (n : ℕ) (x y : Rd d) :
    ∫ w, addFun h f (bumpTest n w) ∂(segMeasure x y) =
      (∫ w, h (bumpTest n w) ∂(segMeasure x y)) + ∫ w, ofCont f (bumpTest n w) ∂(segMeasure x y) := by
  rw [← integral_add (integrable_apply_bumpTest_segMeasure h n x y)
    (integrable_apply_bumpTest_segMeasure (ofCont f) n x y)]
  rfl

/-! ### Adding a continuous function -/

/-- **`H_{xy}(h + f) = H_{xy}(h) + ∫ f dμ_[x,y]` wherever the defining limit of `h` exists** (deterministic), and
then the defining sequence of `h + f` converges too. -/
theorem segPairing_addFun_of_tendsto {h : DistRd d} {x y : Rd d} {a : ℝ}
    (ha : Tendsto (fun n : ℕ => ∫ w, h (bumpTest n w) ∂(segMeasure x y)) atTop (𝓝 a))
    (f : C(Rd d, ℝ)) :
    Tendsto (fun n : ℕ => ∫ w, addFun h f (bumpTest n w) ∂(segMeasure x y)) atTop
        (𝓝 (segPairing h x y + ∫ w, f w ∂(segMeasure x y))) ∧
      segPairing (addFun h f) x y = segPairing h x y + ∫ w, f w ∂(segMeasure x y) := by
  have hseg : segPairing h x y = a := ha.limUnder_eq
  have hT : Tendsto (fun n : ℕ => ∫ w, addFun h f (bumpTest n w) ∂(segMeasure x y)) atTop
      (𝓝 (segPairing h x y + ∫ w, f w ∂(segMeasure x y))) := by
    rw [hseg]
    simp_rw [integral_addFun_bumpTest]
    exact ha.add (tendsto_integral_ofCont_bumpTest f x y)
  exact ⟨hT, hT.limUnder_eq⟩

/-- **Adding a continuous function to the pinned LGF** (every `d ≥ 2`, any probability space): almost surely,
simultaneously for every continuous `f`, `H_{xy}(h + f) = H_{xy}(h) + ∫ f dμ_[x,y]` for all `x ≠ y`,
`L_{xy}(h + f) = L_{xy}(h) + |x - y| ∫ f dμ_[x,y]` for all `x, y`, and `(x, y) ↦ L_{xy}(h + f)` is continuous. -/
theorem segPairing_addFun (hS : SegPairingSpecStmt) (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ f : C(Rd d, ℝ),
      (∀ x y : Rd d, x ≠ y →
        segPairing (addFun (h ω) f) x y = segPairing (h ω) x y + ∫ w, f w ∂(segMeasure x y)) ∧
      (∀ x y : Rd d, segLenPairing (addFun (h ω) f) x y =
        segLenPairing (h ω) x y + dist x y * ∫ w, f w ∂(segMeasure x y)) ∧
      Continuous (fun p : Rd d × Rd d => segLenPairing (addFun (h ω) f) p.1 p.2) := by
  filter_upwards [(hS d hd P h hh).1] with ω ⟨hcont, hconv⟩ f
  have hH : ∀ x y : Rd d, x ≠ y →
      segPairing (addFun (h ω) f) x y = segPairing (h ω) x y + ∫ w, f w ∂(segMeasure x y) :=
    fun x y hxy => (segPairing_addFun_of_tendsto (hconv x y hxy) f).2
  have hL : ∀ x y : Rd d, segLenPairing (addFun (h ω) f) x y =
      segLenPairing (h ω) x y + dist x y * ∫ w, f w ∂(segMeasure x y) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp [segLenPairing]
    · simp only [segLenPairing, hH x y hxy]
      ring
  refine ⟨hH, hL, ?_⟩
  simp_rw [hL]
  exact hcont.add ((continuous_fst.dist continuous_snd).mul
    (continuous_integral_segMeasure_of_continuous f.continuous))

/-! ### Similarity covariance: deterministic layer -/

theorem testRotPull_bumpTest (O : Rd d ≃ₗᵢ[ℝ] Rd d) (n : ℕ) (x : Rd d) :
    testRotPull O (bumpTest n x) = bumpTest n (O x) := by
  apply TestFunction.ext
  intro y
  rw [testRotPull_apply, bumpTest_apply, bumpTest_apply]
  congr 1
  apply radialProfile_eq_of_norm_eq
  simp only [norm_smul, Real.norm_eq_abs]
  congr 1
  rw [← O.norm_map (O.symm y - x)]
  simp only [map_sub, O.apply_symm_apply]

/-- Orthogonal images of segment measures: `O_* μ_[x,y] = μ_[Ox, Oy]`. -/
theorem map_segMeasure_rot (O : Rd d ≃ₗᵢ[ℝ] Rd d) (x y : Rd d) :
    (segMeasure x y).map O = segMeasure (O x) (O y) := by
  rw [segMeasure_eq_map_I, segMeasure_eq_map_I,
    Measure.map_map O.continuous.measurable (continuous_segPt x y).measurable]
  congr 1
  funext t
  simp only [Function.comp_apply, map_add, map_smul, map_sub]

/-- `ρ^{-d} (μ_[x,y] * ψ_ε)((· - z)/ρ) = μ_[ρx+z, ρy+z] * ψ_{ρε}` (`ρ, ε > 0`). -/
theorem smul_testAffinePull_segMol {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (z x y : Rd d) :
    ((ρ ^ d)⁻¹) • testAffinePull ρ z (segMol ε x y) = segMol (ρ * ε) (ρ • x + z) (ρ • y + z) := by
  ext w
  rw [smul_apply, smul_eq_mul, testAffinePull_apply hρ.ne', segMol_apply hε.ne',
    segMol_apply (mul_pos hρ hε).ne', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  have harg : ε⁻¹ • (ρ⁻¹ • (w - z) - (x + (t : ℝ) • (y - x))) =
      (ρ * ε)⁻¹ • (w - (ρ • x + z + (t : ℝ) • (ρ • y + z - (ρ • x + z)))) := by
    have e1 : w - (ρ • x + z + (t : ℝ) • (ρ • y + z - (ρ • x + z))) =
        (w - z) - ρ • (x + (t : ℝ) • (y - x)) := by
      have e0 : ρ • y + z - (ρ • x + z) = ρ • (y - x) := by rw [smul_sub]; abel
      rw [e0, smul_add, smul_comm ρ (t : ℝ) (y - x)]; abel
    rw [e1, mul_inv, mul_comm ρ⁻¹ ε⁻¹, mul_smul, smul_sub ρ⁻¹ (w - z) (ρ • _),
      smul_smul ρ⁻¹ ρ, inv_mul_cancel₀ hρ.ne', one_smul]
  rw [harg, mul_pow]
  ring

/-- **The mollified segment pairings of `h^{z,r,O}`** (every distribution `g`, `r > 0`): the `n`-th one on `[x, y]`
is `⟨g, μ_[z+rOx, z+rOy] * ψ_{r 2^{-n}}⟩ - g_r(z)`. -/
theorem integral_simField_bumpTest (z : Rd d) {r : ℝ} (hr : 0 < r)
    (O : Rd d ≃ₗᵢ[ℝ] Rd d) (g : DistRd d) (n : ℕ) (x y : Rd d) :
    ∫ w, simField z r O g (bumpTest n w) ∂(segMeasure x y) =
      g (segMol (r * ((2 : ℝ) ^ n)⁻¹) (z + r • O x) (z + r • O y)) - sphereAvg g r z := by
  set k := HigherDimLQGMetric.affineComp r z g with hk
  set c := -sphereAvg g r z with hc
  have e1 : ∀ w, simField z r O g (bumpTest n w) = k (bumpTest n (O w)) + c := by
    intro w
    rw [simField, rotDistRd_apply, testRotPull_bumpTest, addConst_apply, integral_bumpTest, mul_one]
  have hkc : Continuous fun v => k (bumpTest n v) := continuous_apply_bumpTest k n
  have e2 : ∫ w, k (bumpTest n (O w)) ∂(segMeasure x y) =
      ∫ v, k (bumpTest n v) ∂(segMeasure (O x) (O y)) := by
    rw [← map_segMeasure_rot, integral_map O.continuous.measurable.aemeasurable
      hkc.aestronglyMeasurable]
  have hint : Integrable (fun w => k (bumpTest n (O w))) (segMeasure x y) := by
    have := integrable_apply_bumpTest_segMeasure k n (O x) (O y)
    rw [← map_segMeasure_rot] at this
    exact (integrable_map_measure hkc.aestronglyMeasurable
      O.continuous.measurable.aemeasurable).1 this
  simp_rw [e1]
  rw [integral_add hint (integrable_const c), e2, integral_const, probReal_univ, one_smul,
    ← apply_segBump, ← segMol_two_pow_inv, hk, affineComp_apply_eq_apply_smul,
    smul_testAffinePull_segMol hr (by positivity), hc, add_comm (r • O x), add_comm (r • O y)]
  ring

/-! ### Similarity covariance: the almost-sure identity -/

theorem integral_bumpTest_segMeasure_eq_segMol (g : DistRd d) (n : ℕ) (x y : Rd d) :
    ∫ w, g (bumpTest n w) ∂(segMeasure x y) = g (segMol ((2 : ℝ) ^ n)⁻¹ x y) := by
  rw [segMol_two_pow_inv, apply_segBump]

theorem abs_mul_two_pow_inv_sub {r : ℝ} (n : ℕ) :
    |r * ((2 : ℝ) ^ n)⁻¹ - ((2 : ℝ) ^ n)⁻¹| = |r - 1| * (1 / 2) ^ n := by
  rw [← sub_one_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹), one_div,
    inv_pow]

/-- The spec under the pinned law, transferred to `h^{z,r,O}`. -/
theorem ae_spec_simField (hS : SegPairingSpecStmt) (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P)
    (z : Rd d) {r : ℝ} (hr : 0 < r) (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    ∀ᵐ ω ∂P, Continuous (fun p : Rd d × Rd d => segLenPairing (simField z r O (h ω)) p.1 p.2) ∧
      ∀ x y : Rd d, x ≠ y →
        Tendsto (fun n : ℕ => ∫ w, simField z r O (h ω) (bumpTest n w) ∂(segMeasure x y)) atTop
          (𝓝 (segPairing (simField z r O (h ω)) x y)) := by
  have hspec := normLGFLaw_spec d hd
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  have hlaw := (hS d hd (normLGFLaw d) id hspec.2.1).1
  rw [← map_simField hd hh z hr O] at hlaw
  exact ae_of_ae_map ((measurable_simField z O).comp hh.1.measurable).aemeasurable hlaw

/-- The similarity identity at one fixed pair `x ≠ y`. -/
theorem ae_segPairing_simField_pair (hS : SegPairingSpecStmt) (hd : 2 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) (z : Rd d) {r : ℝ} (hr : 0 < r) (O : Rd d ≃ₗᵢ[ℝ] Rd d)
    {x y : Rd d} (hxy : x ≠ y) :
    ∀ᵐ ω ∂P, segPairing (h ω) (z + r • O x) (z + r • O y) =
      sphereAvg (h ω) r z + segPairing (simField z r O (h ω)) x y := by
  have : NeZero d := ⟨by omega⟩
  set x' := z + r • O x with hx'
  set y' := z + r • O y with hy'
  have hxy' : x' ≠ y' := by
    intro he
    apply hxy
    have : r • O x = r • O y := add_left_cancel he
    exact O.injective (smul_right_injective _ hr.ne' this)
  have hr' : 0 < ‖y' - x'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxy'))
  obtain ⟨C, hC0, hC⟩ := exists_abs_logCov_segLaw_le d
  set D : ℕ → Ω → ℝ := fun n ω =>
    h ω (segMol (r * ((2 : ℝ) ^ n)⁻¹) x' y') - h ω (segMol ((2 : ℝ) ^ n)⁻¹ x' y') with hD
  have hbound : ∀ n : ℕ, Integrable (fun ω => D n ω ^ 2) P ∧
      ∫ ω, D n ω ^ 2 ∂P ≤ C * |r - 1| / ‖y' - x'‖ * (1 / 2) ^ n := by
    intro n
    obtain ⟨hi, he⟩ := sq_mol hh.1 (P := P) (ε := r * ((2 : ℝ) ^ n)⁻¹) (ε' := ((2 : ℝ) ^ n)⁻¹)
      (by positivity) (by positivity) x' y' x' y'
    refine ⟨hi, ?_⟩
    rw [he]
    refine (le_abs_self _).trans ((hC x' y' _ x' y' _ hxy' hxy').trans (le_of_eq ?_))
    simp only [segCpl, sub_self, norm_zero, zero_add, min_self]
    rw [abs_mul_two_pow_inv_sub]
    ring
  have hD0 : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop (𝓝 0) :=
    LQGMetric.CircleAvg.ae_tendsto_zero_of_sq_le (fun n => (hbound n).1) (by norm_num)
      (by norm_num) fun n => (hbound n).2
  filter_upwards [hD0, (hS d hd P h hh).1, ae_spec_simField hS hd hh z hr O] with ω h0 ⟨_hB0, hB⟩ ⟨_hA0, hA⟩
  have hB' := hB x' y' hxy'
  simp_rw [integral_bumpTest_segMeasure_eq_segMol] at hB'
  have hA' := hA x y hxy
  simp_rw [integral_simField_bumpTest z hr O] at hA'
  have h3 : Tendsto (fun n => D n ω) atTop
      (𝓝 ((segPairing (simField z r O (h ω)) x y + sphereAvg (h ω) r z) - segPairing (h ω) x' y')) := by
    refine ((hA'.add tendsto_const_nhds).sub hB').congr fun n => ?_
    simp only [hD]
    ring
  have := tendsto_nhds_unique h3 h0
  linarith

/-- **Similarity covariance of the segment pairing** (every `d ≥ 2`; the identity of G Lemma 4.4, with
G (1.1)(iii)): for every pinned LGF `h` on any probability space, fixed `z`, `r > 0` and orthogonal `O`, almost surely,
simultaneously for all `x, y`: `H_{z+rOx, z+rOy}(h) = h_r(z) + H_{xy}(h^{z,r,O})` if `x ≠ y`, and
`L_{z+rOx, z+rOy}(h) = r (|x - y| h_r(z) + L_{xy}(h^{z,r,O}))`. (`h^{z,r,O}` is again pinned: `map_simField`.) -/
theorem segPairing_simField (hS : SegPairingSpecStmt) (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d) (hh : IsNormalizedLGF h P)
    (z : Rd d) {r : ℝ} (hr : 0 < r) (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    ∀ᵐ ω ∂P,
      (∀ x y : Rd d, x ≠ y → segPairing (h ω) (z + r • O x) (z + r • O y) =
        sphereAvg (h ω) r z + segPairing (simField z r O (h ω)) x y) ∧
      ∀ x y : Rd d, segLenPairing (h ω) (z + r • O x) (z + r • O y) =
        r * (dist x y * sphereAvg (h ω) r z + segLenPairing (simField z r O (h ω)) x y) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (Rd d × Rd d)
  have hdist : ∀ x y : Rd d, dist (z + r • O x) (z + r • O y) = r * dist x y := by
    intro x y
    rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hr, O.dist_map]
  -- the `L` identity at one pair, from the `H` identity
  have hLof : ∀ ω x y, (x ≠ y → segPairing (h ω) (z + r • O x) (z + r • O y) =
      sphereAvg (h ω) r z + segPairing (simField z r O (h ω)) x y) →
      segLenPairing (h ω) (z + r • O x) (z + r • O y) =
        r * (dist x y * sphereAvg (h ω) r z + segLenPairing (simField z r O (h ω)) x y) := by
    intro ω x y hxy
    by_cases he : x = y
    · subst he; simp [segLenPairing]
    · simp only [segLenPairing, hdist, hxy he]
      ring
  have hS' : ∀ᵐ ω ∂P, ∀ p ∈ S, p.1 ≠ p.2 →
      segPairing (h ω) (z + r • O p.1) (z + r • O p.2) =
        sphereAvg (h ω) r z + segPairing (simField z r O (h ω)) p.1 p.2 := by
    rw [ae_ball_iff hSc]
    intro p _
    by_cases hp : p.1 = p.2
    · exact ae_of_all _ fun ω h' => absurd hp h'
    · filter_upwards [ae_segPairing_simField_pair hS hd hh z hr O hp] with ω hω _ using hω
  filter_upwards [hS', (hS d hd P h hh).1, ae_spec_simField hS hd hh z hr O] with ω hω ⟨hcB, _hB1⟩ ⟨hcA, _hA1⟩
  have hL : ∀ x y : Rd d, segLenPairing (h ω) (z + r • O x) (z + r • O y) =
      r * (dist x y * sphereAvg (h ω) r z + segLenPairing (simField z r O (h ω)) x y) := by
    have hcont1 : Continuous fun p : Rd d × Rd d =>
        segLenPairing (h ω) (z + r • O p.1) (z + r • O p.2) := by
      have hO : Continuous fun v : Rd d => z + r • O v :=
        continuous_const.add (O.continuous.const_smul r)
      have hm : Continuous fun p : Rd d × Rd d => (z + r • O p.1, z + r • O p.2) :=
        (hO.comp continuous_fst).prodMk (hO.comp continuous_snd)
      exact Continuous.comp (g := fun q : Rd d × Rd d => segLenPairing (h ω) q.1 q.2)
        (f := fun p : Rd d × Rd d => (z + r • O p.1, z + r • O p.2)) hcB hm
    have hcont2 : Continuous fun p : Rd d × Rd d =>
        r * (dist p.1 p.2 * sphereAvg (h ω) r z + segLenPairing (simField z r O (h ω)) p.1 p.2) :=
      continuous_const.mul (((continuous_fst.dist continuous_snd).mul continuous_const).add hcA)
    have hEq : EqOn (fun p : Rd d × Rd d => segLenPairing (h ω) (z + r • O p.1) (z + r • O p.2))
        (fun p : Rd d × Rd d =>
          r * (dist p.1 p.2 * sphereAvg (h ω) r z + segLenPairing (simField z r O (h ω)) p.1 p.2)) S :=
      fun p hp => hLof ω p.1 p.2 (hω p hp)
    have heq := Continuous.ext_on hSd hcont1 hcont2 hEq
    intro x y
    exact congrFun heq (x, y)
  refine ⟨fun x y hxy => ?_, hL⟩
  have h1 := hL x y
  simp only [segLenPairing, hdist] at h1
  have hd0 : 0 < dist x y := dist_pos.2 hxy
  have : r * dist x y * segPairing (h ω) (z + r • O x) (z + r • O y) =
      r * dist x y * (sphereAvg (h ω) r z + segPairing (simField z r O (h ω)) x y) := by
    rw [h1]; ring
  exact mul_left_cancel₀ (mul_pos hr hd0).ne' this

end SmallParameterAllDim.G
