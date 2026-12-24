import AlmostSureLFPP.SkelD2
import AlmostSureLFPP.NzrMedian
import AlmostSureLFPP.SlfLevel

/-!
# Step D5 (ratio limits): tools

The core is `SkelCh.ratio_core` in `SkelChFit.lean`: a family of random continuous fields `φ_ε` with `m_ε^{-1} T_ε → D_h` in probability; for one `λ > 0` a second pinned field `h'` and a family `φ'_ε` with `φ_{λε}(λ x) = φ'_ε(x) + c`, `D_h(λx,λy) = λ^{ψq} e^{ψc} D_{h'}(x,y)`, and the same median of the shell cost for `φ_ε` and `φ'_ε`. Then `m_{λε}/m_ε → λ^{1-ψq}`.

Proof. Let `X_ε`, `X'_ε` be the costs of the shell `a, 2a` for `φ_ε`, `φ'_ε`. The cost of the shell `λa, 2λa` for `φ_{λε}` is `λ e^{ψc} X'_ε`, that for `D_h` is `λ^{ψq} e^{ψc} X'_0`. So D1 at the radii `λa, 2λa` gives `X'_ε / (m_{λε} λ^{ψq-1}) → X'_0` in probability,
the factor `e^{ψc}` cancels. The medians of `X_ε`, `X'_ε` are equal, those of `X_0`, `X'_0` too, and D2 gives `Med X_ε / m_ε → M`, `Med X_ε / (m_{λε} λ^{ψq-1}) → M`, `0 < M < ∞`.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance NonposCharge.Proofs
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Rtl

variable {d : ℕ}

/-- Shell costs under a zoom by `l` about `0`. -/
theorem crossT_zoom (l : Scale) {F E : Space d × Space d → ℝ≥0∞} {k : ℝ} (hk : 0 < k) (h : ∀ x y : Space d, F ((0 : Space d) + l.1 • x, (0 : Space d) + l.1 • y) = ENNReal.ofReal k * E (x, y)) (a b : ℝ) :
    crossT F (l.1 * a) (l.1 * b) = ENNReal.ofReal k * crossT E a b := by
  have e0 : affE l (0 : Space d) 0 = 0 := by simp [affE_apply]
  have hA : cbox (0 : Space d) (l.1 * a) = affE l 0 '' cbox 0 a := Set.ext fun y => by
    obtain ⟨x, rfl⟩ := (affE l (0 : Space d)).surjective y
    have h1 := affE_mem_cbox (ϱ := l) (z := (0 : Space d)) (w := 0) (x := x) (t := a)
    rw [e0] at h1
    rw [(affE l 0).injective.mem_set_image, h1]
  have hB : lsph (0 : Space d) (l.1 * b) = affE l 0 '' lsph 0 b := Set.ext fun y => by
    obtain ⟨x, rfl⟩ := (affE l (0 : Space d)).surjective y
    have h1 := affE_mem_lsph (ϱ := l) (z := (0 : Space d)) (w := 0) (x := x) (t := b)
    rw [e0] at h1
    rw [(affE l 0).injective.mem_set_image, h1]
  have h' : ∀ x y : Space d, F (affE l 0 x, affE l 0 y) = ENNReal.ofReal k * E (x, y) := fun x y => by
    rw [affE_apply, affE_apply]; exact h x y
  unfold crossT
  rw [hA, hB, ← setDist_mul _ (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top]
  simp only [setDist, iInf_image, h']

/-- The path metric under a zoom of the field. -/
theorem lfppDist_zoom (ψ : ℝ) (l : Scale) {c : ℝ} {f g : C(Space d, ℝ)} (h : ∀ x, f ((0 : Space d) + l.1 • x) = g x + c) (x y : Space d) :
    lfppDist ψ f ((0 : Space d) + l.1 • x, (0 : Space d) + l.1 • y) = ENNReal.ofReal (l.1 * Real.exp (ψ * c)) * lfppDist ψ g (x, y) := by
  have h1 := congrArg (fun F : ExtMetric (Space d) => F (x, y)) (NonposCharge.Proofs.Apx.affMet_pathMet ψ f (g + ContinuousMap.const _ c) 1 l 0 h)
  simp only [smulMet_apply, affMet_apply, Slf.pathMet_add_const, one_mul] at h1
  have e : ((1 : PosReal) : ℝ) = 1 := rfl
  rw [e, ENNReal.ofReal_one, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul l.2.le] at h1
  have h2 := (pathMet_apply ψ f ((0 : Space d) + l.1 • x) ((0 : Space d) + l.1 • y)).symm
  have h3 := pathMet_apply ψ g x y
  exact h2.trans (h1.trans (congrArg _ h3))

theorem tendsto_mul_scale (l : Scale) : Tendsto (fun ε : Scale => (⟨l.1 * ε.1, mul_pos l.2 ε.2⟩ : Scale)) Assembly.smallScales Assembly.smallScales :=
  ST.tendsto_smallScales.2 (by
    have h0 : Tendsto (Subtype.val : Scale → ℝ) Assembly.smallScales (𝓝 0) := tendsto_comap
    simpa only [mul_zero] using h0.const_mul l.1)

/-- **The shell cost of `D_h`**: measurable, one median, which is positive and finite. -/
theorem shell_limit (nd2 : StD2 d) (hd : 2 ≤ d) {ψ q : ℝ} (hq : IsCh d ψ q) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) :
    ∃ M : ℝ, 0 < M ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
      UniqMed P (fun ω => crossT (D (h ω)) a (2 * a)) ∧ lowerMed P (fun ω => crossT (D (h ω)) a (2 * a)) = ENNReal.ofReal M := by
  obtain ⟨_, h1, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd
  have hm : Measurable fun g => crossT (D g) a (2 * a) := Nzr.measurable_setDist hD (isCompact_cbox (0 : Space d) a) (isCompact_lsph (0 : Space d) (2 * a))
  have e : (fun g => shell a (AllChargeCovariance.intDist (D g).toExtMetric)) =ᵐ[normLGFLaw d] fun g => crossT (D g) a (2 * a) := by
    filter_upwards [ST.ae_isLength hD (normLGFLaw d) id h1] with g hg
    exact congrArg (fun F => crossT F a (2 * a)) (funext fun p => ST.intDist_univ hg p.1 p.2)
  have hu := nd2 hd ψ q D (shell a) hq hD (.shell ha ha') (hm.aemeasurable.congr e.symm)
  have hu' : UniqMed (normLGFLaw d) fun g => crossT (D g) a (2 * a) := fun m hm' => by
    rw [← lowerMed_congr e]
    refine hu m ⟨hm'.1.trans_eq (measure_congr ?_), hm'.2.trans_eq (measure_congr ?_)⟩ <;>
    · filter_upwards [e] with g hg
      exact propext (by rw [hg])
  have hpos : 0 < lowerMed (normLGFLaw d) fun g => crossT (D g) a (2 * a) :=
    lowerMed_pos hm (ae_of_all _ fun g => NonposCharge.Proofs.setDist_pos_of_disjoint (D g) (isCompact_cbox (0 : Space d) a) (isCompact_lsph (0 : Space d) (2 * a)) (disjoint_cbox_lsph (by linarith)))
  have hfin : lowerMed (normLGFLaw d) (fun g => crossT (D g) a (2 * a)) < ∞ := by
    refine lowerMed_lt_top ?_
    filter_upwards [e, Nzr.ae_shell_lt_top (normLGFLaw d) id hd hD h1 ha] with g h2 h3
    exact h2 ▸ h3
  refine ⟨_, ENNReal.toReal_pos hpos.ne' hfin.ne, fun P _ h hh => ⟨uniqMed_comp hd hh hm.aemeasurable hu', ?_⟩⟩
  rw [lowerMed_comp' hd hh hm.aemeasurable, ENNReal.ofReal_toReal hfin.ne]

end AlmostSureLFPP.Rtl
