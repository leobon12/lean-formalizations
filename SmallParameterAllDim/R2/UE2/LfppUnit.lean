import GaussianLQG.Uniform.Star.Inverse
import GaussianLQG.Uniform.CoreDone

/-!
# Unit-scale LFPP crossings: inverse moments of every order on one window (packet RB-UE2, part 1)

The planar inverse moments of GaussianLQG (`inv_moment_unif`, (★) `inv_half`) hold on a window `ξ ≤ min(1/8, 1/q)` that
shrinks with the order `q`. The only reason is the coarse field of the **small** strips: a strip of size `2^{-k}` is
crossed at cost `e^{-ξ sup φ_{0,k}} 2^{-k} L(φ_{k,n})`, and `E e^{qξ sup|φ_{0,k}|}` is only controlled for `qξ ≤ 3/2`
(`lintegral_exp_supPhi_le`, DDDF (2.11)). On **unit-size** strips no coarse field appears, and GaussianLQG's U10
(`Uniform.IfaceMomentsLambdaU`, proved: `ifaceMomentsLambdaU_holds`) gives `E[(λ_n/L_n(R_{1,3}))^q] ≤ C_q` for
**every** `q ≥ 1` on the **fixed** window `ξ ∈ (0, 1/8]`. (U10 is GaussianLQG's consequence of the uniform Gaussian lower
tail `ifaceCor17U` (`Uniform/LowerTail.lean:304`) together with Prop 18 and Thm 20: RB.md §4 repair (b).)

This file proves, for the unit annulus `A(c₀; 1/2, 11/5)` around the centre `c₀ = (1+i)/2` of the block `[0,1]²`:

* `crossC_inv_lfppDist_le` (pathwise): a path from `∂B_{1/2}(c₀) ⊆ [0,1]²` to `∂B_{11/5}(c₀)`, which lies outside the
  open box `(-1,2)²`, crosses one of the four unit strips `RS 0 j` around `[0,1]²` the short way
  (`Uniform.min_short_le_lfppDOn` at level `K = 0`); compare the heat-mollified GFF with `φ_{0,n}` on `[-4,4]²`.
* `unitCross_lfpp`: for every `p ≥ 1` there is `C < ∞` with `E[crossC(λ_n⁻¹ D^{2⁻ⁿ}_h)^{-p}] ≤ C` for every white noise,
  every `ξ ∈ (0, 1/8]` and every `n` — the window does not depend on `p`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SmallParameterAllDim.R2.UE2

open GaussianLQG GaussianLQG.StarBound LQGMetric LQGMetric.DDDF LQGMetric.WhiteNoise

/-! ### The unit annulus and its crossing -/

/-- The centre `c₀ = (1 + i)/2` of the unit block `[0,1]²`. -/
def cz : ℂ := ⟨1 / 2, 1 / 2⟩

/-- The crossing of the unit annulus `A(c₀; 1/2, 11/5)` by a (pseudo)distance `d` on `ℂ` (an `ℝ≥0∞` infimum). -/
def crossC (d : ℂ × ℂ → ℝ) : ℝ≥0∞ :=
  ⨅ z ∈ Metric.sphere cz (1 / 2), ⨅ w ∈ Metric.sphere cz (11 / 5), ENNReal.ofReal (d (z, w))

theorem crossC_inv_le {d : ℂ × ℂ → ℝ} {b : ℝ≥0∞}
    (h : ∀ z ∈ Metric.sphere cz (1 / 2), ∀ w ∈ Metric.sphere cz (11 / 5), (ENNReal.ofReal (d (z, w)))⁻¹ ≤ b) :
    (crossC d)⁻¹ ≤ b :=
  ENNReal.inv_le_iff_inv_le.2 (le_iInf₂ fun z hz => le_iInf₂ fun w hw =>
    ENNReal.inv_le_iff_inv_le.1 (h z hz w hw))

theorem abs_re_sub_le {z : ℂ} : |z.re - 1 / 2| ≤ ‖z - cz‖ := by
  have := Complex.abs_re_le_norm (z - cz)
  simpa [cz] using this

theorem abs_im_sub_le {z : ℂ} : |z.im - 1 / 2| ≤ ‖z - cz‖ := by
  have := Complex.abs_im_le_norm (z - cz)
  simpa [cz] using this

theorem mem_dyBlock_of_mem_sphere {z : ℂ} (hz : z ∈ Metric.sphere cz (1 / 2)) : z ∈ T20.dyBlock 0 (0, 0) := by
  rw [mem_sphere_iff_norm] at hz
  have h1 := abs_re_sub_le (z := z)
  have h2 := abs_im_sub_le (z := z)
  rw [hz, abs_le] at h1 h2
  simp only [T20.dyBlock, Int.cast_zero, zero_add, pow_zero, mul_one, Complex.mem_reProdIm, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem not_mem_interior_hatBox {w : ℂ} (hw : w ∈ Metric.sphere cz (11 / 5)) :
    w ∉ interior (T20D.hatBox 0 (0, 0)) := by
  rw [Uniform.InvMom.interior_hatBox]
  simp only [Int.cast_zero, zero_sub, zero_add, pow_zero, mul_one, Complex.mem_reProdIm, mem_Ioo]
  rintro ⟨⟨a1, a2⟩, b1, b2⟩
  rw [mem_sphere_iff_norm] at hw
  have hsq : ‖w - cz‖ ^ 2 = (w.re - 1 / 2) ^ 2 + (w.im - 1 / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [cz]
    ring
  rw [hw] at hsq
  nlinarith

theorem hatBox_zero_subset_boxOut : T20D.hatBox 0 (0, 0) ⊆ Uniform.boxOut 3 := by
  intro z hz
  simp only [T20D.hatBox, Int.cast_zero, zero_sub, zero_add, pow_zero, mul_one, Complex.mem_reProdIm,
    mem_Icc] at hz
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hz
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem sphere_subset_boxOut {r : ℝ} (hr : r ≤ 3) {z : ℂ} (hz : z ∈ Metric.sphere cz r) : z ∈ Uniform.boxOut 3 := by
  rw [mem_sphere_iff_norm] at hz
  have h1 := abs_re_sub_le (z := z)
  have h2 := abs_im_sub_le (z := z)
  rw [hz, abs_le] at h1 h2
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-! ### The pathwise comparison -/

/-- **Pathwise inverse comparison for the unit annulus.** If `|h*_ε − φ| ≤ s` on `[-4,4]²`, `φ` continuous, `ξ ≥ 0`
and `c > 0`, then `crossC(c⁻¹ D^ε_g)⁻¹ ≤ e^{ξ s} · c / min_j L_φ(RS 0 j)`, the minimum over the four unit strips
around `[0,1]²`. -/
theorem crossC_inv_lfppDist_le {ξ ε c : ℝ} (hξ : 0 ≤ ξ) (hc : 0 < c) {g : DistC}
    {φ : ℂ → ℝ} (hφ : Continuous φ) {s : ℝ}
    (hs : ∀ x ∈ Uniform.boxOut 3, |heatMollify ε g x - φ x| ≤ s) :
    (crossC (fun q => c⁻¹ * lfppDist ξ ε g q))⁻¹ ≤
      ENNReal.ofReal (Real.exp (ξ * s)) * (ENNReal.ofReal c /
        ⨅ j ∈ T20D.shortJ 0 (0, 0), crossLenIn ξ φ (T20D.RS 0 j) (T20D.RS₁ 0 j) (T20D.RS₂ 0 j)) := by
  set f : ℂ → ℝ := heatMollify ε g with hf
  set E : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ξ * s)) with hE
  have hE0 : E ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hEt : E ≠ ⊤ := ENNReal.ofReal_ne_top
  set mφ : ℝ≥0∞ := ⨅ j ∈ T20D.shortJ 0 (0, 0),
    crossLenIn ξ φ (T20D.RS 0 j) (T20D.RS₁ 0 j) (T20D.RS₂ 0 j) with hmφ
  -- the comparison on the strips: `E⁻¹ min L_φ ≤ min L_f`
  have hstrip : E⁻¹ * mφ ≤ ⨅ j ∈ T20D.shortJ 0 (0, 0),
      crossLenIn ξ f (T20D.RS 0 j) (T20D.RS₁ 0 j) (T20D.RS₂ 0 j) := by
    refine le_iInf₂ fun j hj => ?_
    have hsub : T20D.RS 0 j ⊆ Uniform.boxOut 3 :=
      (RS_subset_hatBox hj).trans hatBox_zero_subset_boxOut
    have hcmp : crossLenIn ξ φ (T20D.RS 0 j) (T20D.RS₁ 0 j) (T20D.RS₂ 0 j) ≤
        E * crossLenIn ξ f (T20D.RS 0 j) (T20D.RS₁ 0 j) (T20D.RS₂ 0 j) := by
      have := crossLenIn_le_of_abs_sub_le (ξ := ξ) (f := φ) (g := f) (A := T20D.RS₁ 0 j)
        (B := T20D.RS₂ 0 j) (c := s) fun x hx => by
          rw [abs_sub_comm]; exact hs x (hsub hx)
      rwa [abs_of_nonneg hξ] at this
    calc E⁻¹ * mφ ≤ E⁻¹ * crossLenIn ξ φ (T20D.RS 0 j) (T20D.RS₁ 0 j) (T20D.RS₂ 0 j) :=
          mul_le_mul_right (iInf₂_le j hj) _
      _ ≤ E⁻¹ * (E * crossLenIn ξ f (T20D.RS 0 j) (T20D.RS₁ 0 j) (T20D.RS₂ 0 j)) :=
          mul_le_mul_right hcmp _
      _ = crossLenIn ξ f (T20D.RS 0 j) (T20D.RS₁ 0 j) (T20D.RS₂ 0 j) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hE0 hEt, one_mul]
  refine crossC_inv_le fun z hz w hw => ?_
  set D : ℝ≥0∞ := LFPP.lfppDOn ξ f univ z w with hD
  -- the global distance is finite
  have hDfin : D ≠ ⊤ := by
    have hz' := sphere_subset_boxOut (by norm_num) hz
    have hw' := sphere_subset_boxOut (by norm_num) hw
    have h1 : D ≤ ENNReal.ofReal (Real.exp (|ξ| * s)) * LFPP.lfppDOn ξ φ (Uniform.boxOut 3) z w :=
      (lfppDOn_univ_le _ z w).trans (DFGPS.lfppDOn_le_of_abs_sub_le hs z w)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (lfppDOn_ne_top (ξ := ξ) hφ (convex_boxOut 3) hz' hw')) h1
  -- the planar lemma at level `0` and the comparison: `E⁻¹ min L_φ ≤ D`
  have hlow : E⁻¹ * mφ ≤ D :=
    hstrip.trans (Uniform.min_short_le_lfppDOn ξ f 0 (0, 0) (mem_dyBlock_of_mem_sphere hz)
      (not_mem_interior_hatBox hw))
  have hval : ENNReal.ofReal (c⁻¹ * lfppDist ξ ε g (z, w)) = ENNReal.ofReal c⁻¹ * D := by
    show ENNReal.ofReal (c⁻¹ * (lfppDistE ξ ε g z w).toReal) = _
    rw [LFPP.lfppDistE_eq_lfppDOn, ENNReal.ofReal_mul (inv_pos.2 hc).le,
      ENNReal.ofReal_toReal hDfin]
  have hc0 : ENNReal.ofReal c⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hc)).ne'
  rw [hval]
  calc (ENNReal.ofReal c⁻¹ * D)⁻¹ ≤ (ENNReal.ofReal c⁻¹ * (E⁻¹ * mφ))⁻¹ :=
        ENNReal.inv_le_inv.2 (mul_le_mul_right hlow _)
    _ = ENNReal.ofReal c * (E * mφ⁻¹) := by
        rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top),
          ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hEt)) (Or.inl (ENNReal.inv_ne_top.2 hE0)),
          inv_inv, ← ENNReal.ofReal_inv_of_pos (inv_pos.2 hc), inv_inv]
    _ = E * (ENNReal.ofReal c / mφ) := by
        rw [div_eq_mul_inv, mul_left_comm]

/-! ### One unit strip: every order on the window `(0, 1/8]` -/

/-- The crossing of `R_{1,3}` by a continuous weight is positive and finite. -/
theorem rectLen_toReal_pos {ξ : ℝ} {f : ℂ → ℝ} (hf : Continuous f) : 0 < (rectLen ξ f (rectAB 1 3)).toReal := by
  obtain ⟨M, hM⟩ := (MarkedRect.isCompact_toSet (rectAB 1 3)).exists_bound_of_continuousOn hf.continuousOn
  have h := (Uniform.InvMom.toReal_rectLen_ge (ξ := ξ) hf (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 3)
    (M := M) fun x hx => by simpa [Real.norm_eq_abs] using hM x hx).2
  exact lt_of_lt_of_le (by positivity) h

/-- **One unit strip, every order.** For `q ≥ 1` there is `C` such that for every white noise, every `ξ ∈ (0, 1/8]`,
every `n` and every strip `RS 0 j`: `E[(λ_n / L_{φ_{0,n}}(RS 0 j))^q] ≤ C` (U10 + motion invariance). -/
theorem unitStrip_moment {q : ℝ} (hq : 1 ≤ q) : ∃ C : ℝ,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : LQGMetric.WhiteNoise.WNSpace → Ω → ℝ}, IsWhiteNoise P W →
      ∀ ξ ∈ Set.Ioc (0 : ℝ) (1 / 8), ∀ (n : ℕ) (j : Circle × ℂ),
        ∫⁻ ω, (ENNReal.ofReal (lambdaN ξ W P n) /
          crossLenIn ξ (fun x => phiMN W P 0 n x ω) (T20D.RS 0 j) (T20D.RS₁ 0 j) (T20D.RS₂ 0 j)) ^ q ∂P ≤
          ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := Uniform.ifaceMomentsLambdaU_holds q hq
  refine ⟨C, fun {Ω} _ {P} {W} hW ξ hξ n j => ?_⟩
  have hq0 : 0 ≤ q := by linarith
  have hlam0 : 0 ≤ lambdaN ξ W P n := (lambdaN_pos hW n).le
  have hg : Measurable fun L : ℝ≥0∞ => (ENNReal.ofReal (lambdaN ξ W P n) / L) ^ q :=
    (measurable_const.div measurable_id).pow_const q
  rw [Uniform.InvMom.lintegral_stripLen_eq hW n 0 j hg]
  have e : rectAB ((2 : ℝ)⁻¹ ^ 0) ((2 : ℝ)⁻¹ ^ 0 * 3) = rectAB 1 3 := by norm_num
  rw [e]
  have hφ := isPhiVersion_phiMN hW (Nat.zero_le n)
  have hpt : ∀ ω, (ENNReal.ofReal (lambdaN ξ W P n) / rectLen ξ (fun x => phiMN W P 0 n x ω) (rectAB 1 3)) ^ q =
      ENNReal.ofReal ((lambdaN ξ W P n / lenObs ξ (phiMN W P 0 n) (rectAB 1 3) ω) ^ q) := fun ω =>
    Uniform.InvMom.ofReal_div_rpow_eq hlam0 (rectLen_toReal_pos (hφ.cont ω)) hq0
  simp_rw [hpt]
  exact (hC hW ξ hξ n 1 3 (by simp [Uniform.shapeSet])).2

/-! ### The unit annulus: every order on the window `(0, 1/8]` -/

/-- **Inverse moments of every order of the unit-annulus crossing of normalized LFPP, on one window.** For every
`p ≥ 1` there is `C < ∞` such that for every white noise `W` on any probability space, the normalized whole-plane GFF
`h = h₀ − (h₀)_1(0)` built from it, every `ξ ∈ (0, 1/8]` and every `n`:
`E[crossC(λ_n⁻¹ D^{2⁻ⁿ}_h)^{-p}] ≤ C`. -/
theorem unitCross_lfpp {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : LQGMetric.WhiteNoise.WNSpace → Ω → ℝ} {h₀ : Ω → DistC},
      IsWhiteNoise P W → IsWholePlaneGFF h₀ P →
      (∀ φ : TestC, (fun ω => h₀ ω φ) =ᵐ[P] W (GFFExist.testL2 φ)) →
      ∀ ξ ∈ Set.Ioc (0 : ℝ) (1 / 8), ∀ n : ℕ,
        ∫⁻ ω, (crossC (fun z => (lambdaN ξ W P n)⁻¹ *
            lfppDist ξ ((2 : ℝ)⁻¹ ^ n) (addConst (h₀ ω) (-circleAvg (h₀ ω) 1 0)) z))⁻¹ ^ p ∂P ≤ C := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨C₁, hC₁⟩ := unitStrip_moment (q := 2 * p) (by linarith)
  obtain ⟨Cv, cv, hCv, hcv, hT⟩ := FieldCmp.heatMollify_phiMN_tail_unif.{0} (isCompact_boxOut 3)
  set M : ℝ≥0∞ := ENNReal.ofReal
    (2 * Cv * Real.exp (2 * p + (2 * p + Real.log 2) ^ 2 / (4 * cv))) with hM
  refine ⟨M + 4 * ENNReal.ofReal C₁, ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top⟩,
    fun {Ω} _ {P} {W} {h₀} hW hh hae ξ hξ n => ?_⟩
  -- the shifted noise `W'_n`, the field `φ_{0,n}[W'_n]` and the comparison supremum `S_n`
  set a : ℝ := ((2 : ℝ)⁻¹ ^ n) ^ 2 with ha
  have hW' : IsWhiteNoise P (FieldCmp.shiftWN a W) := FieldCmp.isWhiteNoise_shiftWN hW a
  have hφc : ∀ ω, Continuous fun x => phiMN (FieldCmp.shiftWN a W) P 0 n x ω :=
    (isPhiVersion_phiMN hW' (Nat.zero_le n)).cont
  set Y : Ω → ℝ≥0∞ := fun ω => ⨆ z ∈ Uniform.boxOut 3, ENNReal.ofReal
    |heatMollify ((2 : ℝ)⁻¹ ^ n) (addConst (h₀ ω) (-circleAvg (h₀ ω) 1 0)) z -
      phiMN (FieldCmp.shiftWN a W) P 0 n z ω| with hY
  have htail : ∀ k : ℕ, P {ω | ENNReal.ofReal k ≤ Y ω} ≤
      ENNReal.ofReal (Cv * Real.exp (-cv * (k : ℝ) ^ 2)) :=
    fun k => hT hW hh hae n k (Nat.cast_nonneg k)
  obtain ⟨G, hGm, hGY, hGint⟩ :=
    exists_measurable_exp_majorant P Y (a := 2 * p) (by positivity) hCv.le hcv htail
  have hfin : ∀ᵐ ω ∂P, Y ω ≠ ⊤ := by
    refine ae_iff.2 ?_
    simpa only [ne_eq, not_not] using measure_eq_top_eq_zero_of_tail P Y hcv htail
  -- the normalization
  have hc : 0 < lambdaN ξ W P n := lambdaN_pos hW n
  have hlam : lambdaN ξ (FieldCmp.shiftWN a W) P n = lambdaN ξ W P n :=
    FieldCmp.lambdaN_shiftWN hW a ξ n
  have hξ0 : 0 ≤ ξ := hξ.1.le
  have hξ1 : ξ ≤ 1 := hξ.2.trans (by norm_num)
  set F : Circle × ℂ → Ω → ℝ≥0∞ := fun j ω => (ENNReal.ofReal (lambdaN ξ W P n) /
    crossLenIn ξ (fun x => phiMN (FieldCmp.shiftWN a W) P 0 n x ω) (T20D.RS 0 j) (T20D.RS₁ 0 j)
      (T20D.RS₂ 0 j)) ^ (2 * p) with hF
  set H : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (lambdaN ξ W P n) /
    ⨅ j ∈ T20D.shortJ 0 (0, 0), crossLenIn ξ (fun x => phiMN (FieldCmp.shiftWN a W) P 0 n x ω)
      (T20D.RS 0 j) (T20D.RS₁ 0 j) (T20D.RS₂ 0 j) with hH
  -- the strips: union bound and U10
  have hFm : ∀ j, Measurable (F j) := fun j =>
    (((measurable_const.div measurable_id).pow_const (2 * p) :
      Measurable fun x : ℝ≥0∞ => (ENNReal.ofReal (lambdaN ξ W P n) / x) ^ (2 * p))).comp
      (Uniform.InvMom.measurable_stripLen hW' (Nat.zero_le n) 0 j)
  have hHF : ∀ ω, H ω ^ (2 * p) ≤ ∑ j ∈ T20D.shortJ 0 (0, 0), F j ω := fun ω =>
    Uniform.InvMom.div_biInf_rpow_le_sum _ _ _ (by linarith)
  have hFint : ∀ j, ∫⁻ ω, F j ω ∂P ≤ ENNReal.ofReal C₁ := fun j => by
    have := hC₁ hW' ξ hξ n j
    rwa [hlam] at this
  have hHint : ∫⁻ ω, H ω ^ (2 * p) ∂P ≤ 4 * ENNReal.ofReal C₁ := by
    calc ∫⁻ ω, H ω ^ (2 * p) ∂P ≤ ∫⁻ ω, ∑ j ∈ T20D.shortJ 0 (0, 0), F j ω ∂P := lintegral_mono hHF
      _ = ∑ j ∈ T20D.shortJ 0 (0, 0), ∫⁻ ω, F j ω ∂P :=
          lintegral_finsetSum _ fun j _ => hFm j
      _ ≤ ∑ _j ∈ T20D.shortJ 0 (0, 0), ENNReal.ofReal C₁ := Finset.sum_le_sum fun j _ => hFint j
      _ = (T20D.shortJ 0 (0, 0)).card * ENNReal.ofReal C₁ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * ENNReal.ofReal C₁ := by
          gcongr
          exact_mod_cast T20D.card_shortJ_le 0 (0, 0)
  -- the pathwise bound
  have hpt : ∀ᵐ ω ∂P, (crossC (fun z => (lambdaN ξ W P n)⁻¹ *
      lfppDist ξ ((2 : ℝ)⁻¹ ^ n) (addConst (h₀ ω) (-circleAvg (h₀ ω) 1 0)) z))⁻¹ ^ p ≤
      G ω + H ω ^ (2 * p) := by
    filter_upwards [hfin] with ω hω
    have hs : ∀ x ∈ Uniform.boxOut 3,
        |heatMollify ((2 : ℝ)⁻¹ ^ n) (addConst (h₀ ω) (-circleAvg (h₀ ω) 1 0)) x -
          phiMN (FieldCmp.shiftWN a W) P 0 n x ω| ≤ (Y ω).toReal :=
      fun x hx => abs_le_toReal_iSup hω hx
    have hI := crossC_inv_lfppDist_le hξ0 hc (hφc ω) hs
    have hE := ofReal_exp_rpow_le hξ0 hξ1 (ENNReal.toReal_nonneg (a := Y ω)) hp0
    rw [abs_of_nonneg hξ0] at hE
    calc (crossC (fun z => (lambdaN ξ W P n)⁻¹ *
          lfppDist ξ ((2 : ℝ)⁻¹ ^ n) (addConst (h₀ ω) (-circleAvg (h₀ ω) 1 0)) z))⁻¹ ^ p
        ≤ (ENNReal.ofReal (Real.exp (ξ * (Y ω).toReal)) * H ω) ^ p :=
          ENNReal.rpow_le_rpow hI hp0
      _ ≤ ENNReal.ofReal (Real.exp (ξ * (Y ω).toReal)) ^ (2 * p) + H ω ^ (2 * p) :=
          mul_rpow_le_add _ _ hp0
      _ ≤ G ω + H ω ^ (2 * p) := add_le_add_left (hE.trans (hGY ω hω)) _
  calc ∫⁻ ω, (crossC (fun z => (lambdaN ξ W P n)⁻¹ *
        lfppDist ξ ((2 : ℝ)⁻¹ ^ n) (addConst (h₀ ω) (-circleAvg (h₀ ω) 1 0)) z))⁻¹ ^ p ∂P
      ≤ ∫⁻ ω, (G ω + H ω ^ (2 * p)) ∂P := lintegral_mono_ae hpt
    _ = ∫⁻ ω, G ω ∂P + ∫⁻ ω, H ω ^ (2 * p) ∂P := lintegral_add_left' hGm.aemeasurable _
    _ ≤ M + 4 * ENNReal.ofReal C₁ := add_le_add hGint hHint

end SmallParameterAllDim.R2.UE2
