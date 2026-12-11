import PositiveQMetric.S18.AssemblyHybridSort

/-!
# The inserted shortcut curves from the activity

* `exists_curve_of_weightedDistOn_one_lt`: a strict bound on the weight-1 internal cost in a
  region gives an actual curve in the region (continuous in the ambient space, when the metric's
  identity is continuous, and in the metric) with smaller `E`-length;
* `ledgerShortcut_curve_of_rationalActive`: a rational active interval of a constant-speed path gives
  a shortcut interval `[s, t]` and an inserted curve from `γ s` to `γ t` inside the activity region
  with `E`-length `< c₁·L(t − s)` — the inserted curves of `hhybrid_of_swallowed`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

/-- **A curve realizing a strict weight-1 internal bound.** -/
theorem exists_curve_of_weightedDistOn_one_lt {X : Type*} [TopologicalSpace X] (E : ExtMetric X)
    (hval : Continuous E.val) (U : Set X) {x y : X} (hx : x ∈ U) (hy : y ∈ U) {B : ℝ≥0∞}
    (h : E.weightedDistOn (fun _ => 1) U (x, y) < B) :
    ∃ Q : C(unitInterval, X), Q 0 = x ∧ Q 1 = y ∧ (∀ u, Q u ∈ U) ∧
      ContinuousOn (E.pt ∘ IccExtend zero_le_one Q) (Icc 0 1) ∧
      E.len (IccExtend zero_le_one Q) 0 1 < B := by
  have hI : E.internal U (⟨x, hx⟩, ⟨y, hy⟩) < B := by
    rw [weightedDistOn_one_eq_internalEDist] at h
    exact h
  rw [E.internal_eq_iInf_len] at hI
  simp only [iInf_lt_iff] at hI
  obtain ⟨P, a, b, hP, hPU, hPa, hPb, hlen⟩ := hI
  have hab : a ≤ b := hP.1
  set φ : ℝ → ℝ := fun σ => a + σ * (b - a) with hφ
  have hφmaps : MapsTo φ (Icc 0 1) (Icc a b) := by
    intro σ hσ
    simp only [hφ]
    constructor <;> nlinarith [hσ.1, hσ.2]
  have hφc : Continuous φ := by fun_prop
  have hφmono : MonotoneOn φ (Icc 0 1) := by
    intro u _ v _ huv; simp only [hφ]; nlinarith
  have hPX : ContinuousOn P (Icc a b) := hval.comp_continuousOn hP.2
  have hQc : ContinuousOn (P ∘ φ) (Icc 0 1) := hPX.comp hφc.continuousOn hφmaps
  let Q : C(unitInterval, X) :=
    ⟨fun σ => P (φ σ), hQc.comp_continuous continuous_subtype_val (fun σ => σ.2)⟩
  have hQext : EqOn (IccExtend zero_le_one Q) (P ∘ φ) (Icc 0 1) := by
    intro σ hσ
    rw [IccExtend_of_mem zero_le_one _ hσ]
    rfl
  have hφ0 : φ 0 = a := by simp [hφ]
  have hφ1 : φ 1 = b := by simp [hφ]
  refine ⟨Q, ?_, ?_, fun u => hPU (hφmaps u.2), ?_, ?_⟩
  · show P (φ 0) = x; rw [hφ0]; exact hPa
  · show P (φ 1) = y; rw [hφ1]; exact hPb
  · refine ((hP.2.comp hφc.continuousOn hφmaps)).congr fun σ hσ => ?_
    simp only [Function.comp_apply]
    rw [hQext hσ]
    rfl
  · have hcongr : E.len (IccExtend zero_le_one Q) 0 1 = E.len (P ∘ φ) 0 1 := by
      unfold ExtMetric.len
      exact LQGMetric.MetricGeometry.curveLength_congr fun σ hσ => by
        simp only [Function.comp_apply]; rw [hQext hσ]; rfl
    rw [hcongr]
    have hc := LQGMetric.MetricGeometry.curveLength_comp_of_continuousOn_monotoneOn
      (E.pt ∘ P) zero_le_one hφc.continuousOn hφmono
    unfold ExtMetric.len
    change LQGMetric.MetricGeometry.curveLength ((E.pt ∘ P) ∘ φ) 0 1 < B
    rw [hc, hφ0, hφ1]
    exact hlen

/-- **A ledger shortcut with its inserted curve** from a rational active interval of a
constant-speed path. -/
theorem ledgerShortcut_curve_of_rationalActive {X : Type*} [TopologicalSpace X]
    (D E : ExtMetric X) (hval : Continuous E.val) {U : Set X} (γ : ℝ → X) {L thr c1 : ℝ}
    (hc1 : 0 ≤ c1) {L' : NNReal} (hL' : (L' : ℝ) = L)
    (hspeed : Appendix.MetricSpeedBound (fun a b => D (a, b)) γ L' 0 1)
    (hact : S17.RationalActiveInterval D E (fun _ => 1) U thr c1 γ) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ MapsTo γ (Icc s t) U ∧ thr < L * (t - s) ∧
      ∃ Q : C(unitInterval, X), Q 0 = γ s ∧ Q 1 = γ t ∧ (∀ u, Q u ∈ U) ∧
        ContinuousOn (E.pt ∘ IccExtend zero_le_one Q) (Icc 0 1) ∧
        E.len (IccExtend zero_le_one Q) 0 1 ≤ ENNReal.ofReal (c1 * (L * (t - s))) := by
  obtain ⟨q, r, hq0, hqr, hr1, hmaps, hlow, hratio⟩ := hact
  have hsub : ∀ τ ∈ Icc (q : ℝ) r, τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => ⟨hq0.trans hτ.1, hτ.2.trans hr1⟩
  have hspeed' : Appendix.MetricSpeedBound (fun a b => D (a, b)) γ L' q r :=
    fun s hs t ht => hspeed s (hsub s hs) t (hsub t ht)
  have hqr' : (q : ℝ) ≤ r := by exact_mod_cast hqr.le
  have hlen : D.weightedLen (fun _ => 1) γ q r ≤ ENNReal.ofReal (L * (r - q)) := by
    calc D.weightedLen (fun _ => 1) γ q r ≤ ENNReal.ofReal 1 * LQGMetric.MetricGeometry.curveLength (D.pt ∘ γ) q r :=
          HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength fun _ _ => le_rfl
      _ = D.len γ q r := by rw [ENNReal.ofReal_one, one_mul]; rfl
      _ ≤ ENNReal.ofReal (L' * (r - q)) := by
          rw [S14.len_eq_curveLengthWith]; exact hspeed'.curveLength_le
      _ = ENNReal.ofReal (L * (r - q)) := by rw [hL']
  have hx : γ q ∈ U := hmaps ⟨le_rfl, hqr'⟩
  have hy : γ r ∈ U := hmaps ⟨hqr', le_rfl⟩
  have hstrict : E.weightedDistOn (fun _ => 1) U (γ q, γ r) < ENNReal.ofReal (c1 * (L * (r - q))) :=
    calc E.weightedDistOn (fun _ => 1) U (γ q, γ r) < ENNReal.ofReal c1 * D.weightedLen (fun _ => 1) γ q r :=
          hratio
      _ ≤ ENNReal.ofReal c1 * ENNReal.ofReal (L * (r - q)) := mul_le_mul' le_rfl hlen
      _ = ENNReal.ofReal (c1 * (L * (r - q))) := (ENNReal.ofReal_mul hc1).symm
  obtain ⟨Q, hQ0, hQ1, hQU, hQc, hQlen⟩ := exists_curve_of_weightedDistOn_one_lt E hval U hx hy hstrict
  refine ⟨q, r, hq0, (by exact_mod_cast hqr), hr1, hmaps, ?_, Q, hQ0, hQ1, hQU, hQc, hQlen.le⟩
  exact (ENNReal.ofReal_lt_ofReal_iff'.mp (hlow.trans_le hlen)).1

end PositiveQMetric

#print axioms PositiveQMetric.exists_curve_of_weightedDistOn_one_lt
#print axioms PositiveQMetric.ledgerShortcut_curve_of_rationalActive
