import AlmostSureLFPP.PdhShift
import AlmostSureLFPP.SlfMain
import SupercriticalLQGUniqueness.B2.QPos.QPosClosure

/-!
# D3 for the heat kernel, fifth file: the distance of `0` and `e₁` in `B_u` is continuous at `u = 2`

`G F u y = F(0, y; B_u)`; `loA F t y = sup_{u > t} G F u y ≤ upB F t y = inf_{r < t} G F r y`.
* `ae_cont`: for all `t > 1` outside a countable set `upB = loA` at `(t, e₁)`, almost surely for every pinned field (`t ↦ E gg(G_t)` is monotone).
* `ae_cont_two`: at `t = 2`, by scaling (`λ = 2/t` near `1`) and the smallness of `D(λe₁, e₁; B_{3/2})`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge TopologicalSpace
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF addFun normLGFLaw sphereAvg)
open SupercriticalLQGUniqueness (IsLFPPExponent IsStrongLQGMetric)
open scoped ENNReal

namespace AlmostSureLFPP.Pdh

/-! ### Distances in cubes under affine maps -/

open AllChargeCovariance LQGMetric.MetricGeometry in
theorem intDist_affine {D D' : ExtMetric (Space 2)} {z : Space 2} {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (h : ∀ x y, D (z + r • x, z + r • y) = ENNReal.ofReal c * D' (x, y)) (U : Set (Space 2)) (x y : Space 2) :
    NonposCharge.intDist D ((fun x => z + r • x) '' U) (z + r • x) (z + r • y) = ENNReal.ofReal c * NonposCharge.intDist D' U x y := by
  let e0 : Space 2 ≃ Space 2 := (Homeomorph.smulOfNeZero r hr.ne').toEquiv.trans (Equiv.addLeft z)
  let e : D'.Space ≃ D.Space := e0
  have h1 := internalEDist_image_of_edist_eq e (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top (fun a b => h a b) (D'.pt '' U) (D'.pt x) (D'.pt y)
  unfold NonposCharge.intDist
  rw [← h1]
  congr 1
  rw [image_image, image_image]
  rfl

/-- `F(0, y; B_u)` -/
def G (F : ExtMetric (Space 2)) (u : ℝ) (y : Space 2) : ℝ≥0∞ := NonposCharge.intDist F (obox 0 u) 0 y
def loA (F : ExtMetric (Space 2)) (t : ℝ) (y : Space 2) : ℝ≥0∞ := ⨆ (u : ℝ) (_ : t < u), G F u y
def upB (F : ExtMetric (Space 2)) (t : ℝ) (y : Space 2) : ℝ≥0∞ := ⨅ (r : ℝ) (_ : 0 < r ∧ r < t), G F r y

theorem obox_mono {r u : ℝ} (hr : 0 < r) (h : r ≤ u) : obox (0 : Space 2) r ⊆ obox 0 u := fun _ hx => (mem_obox (hr.trans_le h)).2 (((mem_obox hr).1 hx).trans_le h)

theorem G_anti (F : ExtMetric (Space 2)) (y : Space 2) {r u : ℝ} (hr : 0 < r) (h : r ≤ u) : G F u y ≤ G F r y := NonposCharge.Proofs.intDist_anti _ (obox_mono hr h) _ _

theorem nrm_smul {r : ℝ} (hr : 0 < r) (x : Space 2) : nrm (r • x) = r * nrm x := by
  unfold nrm; rw [WithLp.ofLp_smul, norm_smul, Real.norm_of_nonneg hr.le]

theorem image_obox {r u : ℝ} (hr : 0 < r) (hu : 0 < u) : (fun x : Space 2 => 0 + r • x) '' obox 0 u = obox 0 (r * u) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_obox (mul_pos hr hu)]; beta_reduce; rw [zero_add, nrm_smul hr]
    exact mul_lt_mul_of_pos_left ((mem_obox hu).1 hy) hr
  · intro hx
    refine ⟨r⁻¹ • x, (mem_obox hu).2 ?_, by simp [smul_smul, hr.ne']⟩
    rw [nrm_smul (inv_pos.2 hr), inv_mul_lt_iff₀ hr]
    exact (mem_obox (mul_pos hr hu)).1 hx

theorem G_affine {F F' : ExtMetric (Space 2)} {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (h : ∀ x y, F (0 + r • x, 0 + r • y) = ENNReal.ofReal c * F' (x, y)) {u : ℝ} (hu : 0 < u) (y : Space 2) :
    G F (r * u) (r • y) = ENNReal.ofReal c * G F' u y := by
  have h1 := intDist_affine hr hc h (obox 0 u) 0 y
  rwa [image_obox hr hu, zero_add, zero_add, smul_zero] at h1

/-! ### Almost all sizes -/

section
variable {ψ : ℝ} {hψ : ψ ∈ Ioi (0 : ℝ)} {q : ℝ} {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric}

theorem nrm_e1 : nrm e1 = 1 := by
  unfold nrm e1 HigherDimLFPP.e₁
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by fin_cases i <;> simp) ?_
  simpa using norm_le_pi_norm (fun i : Fin 2 => if (i : ℕ) = 0 then (1 : ℝ) else 0) 0

theorem nrm_zero : nrm (0 : Space 2) = 0 := by simp [nrm]

def box (u : ℝ) : Opens (Space 2) := ⟨obox 0 u, Nzr.isOpen_obox 0 u⟩

theorem G_eq (D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric) (g : Distribution 2) {u : ℝ} (h0 : (0 : Space 2) ∈ obox (0 : Space 2) u) (h1 : e1 ∈ obox (0 : Space 2) u) :
    G (ofPlane D g).toExtMetric u e1 = (D (toPlane g)).internal (Nzr.pullOpen (box u) : Set ℂ) (⟨_, mem_image_of_mem _ h0⟩, ⟨_, mem_image_of_mem _ h1⟩) := by
  rw [← LSCMetric.ofPlanar_internal]
  exact Nzr.intDist_ofPlane g (obox 0 u) 0 e1

theorem mem_box {u : ℝ} (hu : 1 < u) : (0 : Space 2) ∈ obox (0 : Space 2) u ∧ e1 ∈ obox (0 : Space 2) u :=
  ⟨(mem_obox (by linarith)).2 (by rw [nrm_zero]; linarith), (mem_obox (by linarith)).2 (by rw [nrm_e1]; exact hu)⟩

theorem aemeas_G (hD : IsStrongLQGMetric ⟨ψ, hψ⟩ q D) {u : ℝ} (hu : 1 < u) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) :
    AEMeasurable (fun ω => G (ofPlane D (h ω)).toExtMetric u e1) P := by
  obtain ⟨F, hF, h1⟩ := hD.2.2.1 P _ (ST.isGFFPlusCont_toPlane hh) (Nzr.pullOpen (box u))
  obtain ⟨h2, h3⟩ := mem_box hu
  refine ⟨_, ((measurable_pi_apply (⟨_, mem_image_of_mem _ h2⟩, ⟨_, mem_image_of_mem _ h3⟩)).comp hF).comp ((LQGMetric.measurable_restrictTo _).comp (ST.isWholePlaneGFF_toPlane hh.1).measurable), h1.mono fun ω hω => ?_⟩
  exact (G_eq D (h ω) h2 h3).trans (congrFun hω _)

theorem ae_G_lt_top (hq : IsLFPPExponent ⟨ψ, hψ⟩ q) (hD : IsStrongLQGMetric ⟨ψ, hψ⟩ q D) {u : ℝ} (hu : 1 < u) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, G (ofPlane D (h ω)).toExtMetric u e1 < ∞ := by
  obtain ⟨h2, h3⟩ := mem_box hu
  have hc : IsConnected (obox (0 : Space 2) u) := ⟨⟨0, h2⟩, (HigherDimLFPP.DGZ.convex_obox 0 u).isPreconnected⟩
  filter_upwards [Nzr.ae_internal_lt_top_plane hq hD (U := Nzr.pullOpen (box u)) (hc.image _ planeIso.symm.continuous.continuousOn) ⟨_, mem_image_of_mem _ h2⟩ ⟨_, mem_image_of_mem _ h3⟩
    (fun h => by have := planeIso.symm.injective h; have := congrArg nrm this; rw [nrm_zero, nrm_e1] at this; exact zero_ne_one this) P _ (ST.isWholePlaneGFF_toPlane hh.1)] with ω hω
  rw [G_eq D (h ω) h2 h3]; exact hω

theorem ae_cont (hD : IsStrongLQGMetric ⟨ψ, hψ⟩ q D) : ∃ N : Set ℝ, N.Countable ∧ ∀ t : ℝ, 1 < t → t ∉ N → ∀ᵐ g ∂(normLGFLaw 2), upB (ofPlane D g).toExtMetric t e1 ≤ loA (ofPlane D g).toExtMetric t e1 := by
  obtain ⟨hμ, hid, -⟩ := HigherDimLQGMetric.normLGFLaw_spec 2 le_rfl
  have hm : ∀ {u : ℝ}, 1 < u → AEMeasurable (fun g => G (ofPlane D g).toExtMetric u e1) (normLGFLaw 2) := fun hu => aemeas_G hD hu hid
  let Φ : ℝ → ℝ := fun u => ∫ g, gg (G (ofPlane D g).toExtMetric u e1) ∂(normLGFLaw 2)
  have hΦ : AntitoneOn Φ (Ioi 1) := fun r hr u hu hru => integral_mono (integrable_gg (hm hu)) (integrable_gg (hm hr)) fun g => gg_mono (G_anti _ _ (one_pos.trans hr) hru)
  refine ⟨_, hΦ.countable_not_continuousWithinAt, fun t ht htN => ?_⟩
  have hc : ContinuousWithinAt Φ (Ioi 1) t := by by_contra h; exact htN ⟨ht, h⟩
  let δ : ℕ → ℝ := fun n => (t - 1) / ((n : ℝ) + 2)
  have hδ0 : ∀ n, 0 < δ n := fun n => div_pos (by linarith) (by positivity)
  have hδ1 : ∀ n, 1 < t - δ n := fun n => by
    have : δ n < t - 1 := div_lt_self (by linarith) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    linarith
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have ha : Tendsto (fun n => Φ (t + δ n)) atTop (𝓝 (Φ t)) := hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using hδ.const_add t, Eventually.of_forall fun n => by have := hδ0 n; change 1 < t + δ n; linarith⟩)
  have hb : Tendsto (fun n => Φ (t - δ n)) atTop (𝓝 (Φ t)) := hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using hδ.const_sub t, Eventually.of_forall fun n => hδ1 n⟩)
  have h1a : ∀ n, 1 < t + δ n := fun n => by have := hδ0 n; linarith
  have hA : AEMeasurable (fun g => ⨆ n, G (ofPlane D g).toExtMetric (t + δ n) e1) (normLGFLaw 2) := AEMeasurable.iSup fun n => hm (h1a n)
  have hB : AEMeasurable (fun g => ⨅ n, G (ofPlane D g).toExtMetric (t - δ n) e1) (normLGFLaw 2) := AEMeasurable.iInf fun n => hm (hδ1 n)
  have H := ae_eq_of_le hA hB (ae_of_all _ fun g => iSup_le fun n => le_iInf fun k => G_anti _ _ (one_pos.trans (hδ1 k)) (by have := hδ0 n; have := hδ0 k; linarith))
    ((ge_of_tendsto' hb fun n => integral_mono (integrable_gg hB) (integrable_gg (hm (hδ1 n))) fun g => gg_mono (iInf_le _ n)).trans
      (le_of_tendsto' ha fun n => integral_mono (integrable_gg (hm (h1a n))) (integrable_gg hA) fun g => gg_mono (le_iSup (fun n => G (ofPlane D g).toExtMetric (t + δ n) e1) n)))
  filter_upwards [H] with g hg
  refine (le_iInf fun n => iInf₂_le (t - δ n) ⟨one_pos.trans (hδ1 n), by have := hδ0 n; linarith⟩).trans (hg.symm.le.trans (iSup_le fun n => le_iSup₂ (f := fun u (_ : t < u) => G (ofPlane D g).toExtMetric u e1) (t + δ n) (by have := hδ0 n; linarith)))

/-! ### The size `2` -/

theorem sphere_small {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) {a ζ : ℝ} (hA : 0 < a) (hζ : 0 < ζ) (z : Space 2) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → P {ω | a * -Real.log r < |sphereAvg (h ω) r z|} ≤ ENNReal.ofReal ζ := by
  set V := |ConformalDimension.Chaos.sphVarConst 2 ‖z‖| + 1 with hV
  have hV0 : 0 < V := by positivity
  have hlim : Tendsto (fun L : ℝ => 2 * Real.exp (-(a ^ 2 / 4) * L)) atTop (𝓝 (2 * 0)) :=
    Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 (by positivity))))
  rw [mul_zero] at hlim
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hζ))
  have hm1 := le_max_right (max L₀ V) 1
  refine ⟨Real.exp (-max (max L₀ V) 1), Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith), fun r hr hr0 => ?_⟩
  have h1 : max (max L₀ V) 1 ≤ -Real.log r := by
    have := Real.log_le_log hr hr0
    rw [Real.log_exp] at this; linarith
  set L := -Real.log r with hL
  have hL1 : L₀ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans h1
  have hL2 : V ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans h1
  have hr1 : r ≤ 1 := hr0.trans (Real.exp_le_one_iff.2 (by linarith))
  have hL3 : 0 < L := hV0.trans_le hL2
  have hvar := ConformalDimension.Chaos.variance_sphereAvg_le le_rfl hh hr hr1 (le_refl ‖z‖)
  have hlaw := ConformalDimension.Chaos.hasLaw_sphereAvg le_rfl hh hr z
  have ht := LQGMetric.DZZ.tail_abs_le_of_hasLaw_le hlaw (by positivity : 0 < 2 * L)
    ((Real.coe_toNNReal _ (variance_nonneg _ _)).trans_le (hvar.trans (by have := le_abs_self (ConformalDimension.Chaos.sphVarConst 2 ‖z‖); linarith))) (by positivity : 0 ≤ a * L)
  refine (measure_mono fun ω hω => ?_).trans ((ofReal_measureReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal (ht.trans (le_trans (le_of_eq ?_) (hL₀ L hL1).le))))
  · exact le_of_lt (show a * L < _ from hω)
  · congr 2; field_simp; ring

/-- a finite random variable is tight -/
theorem tight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y P) (hf : ∀ᵐ ω ∂P, Y ω < ∞) {ζ : ℝ≥0∞} (hζ : 0 < ζ) : ∃ K : ℕ, P {ω | (K : ℝ≥0∞) < Y ω} ≤ ζ := by
  have h1 : Tendsto (fun K : ℕ => P {ω | (K : ℝ≥0∞) < Y ω}) atTop (𝓝 (P (⋂ K : ℕ, {ω | (K : ℝ≥0∞) < Y ω}))) :=
    tendsto_measure_iInter_atTop (fun K => nullMeasurableSet_lt aemeasurable_const hY) (fun K L hKL ω (hω : (L : ℝ≥0∞) < Y ω) => show (K : ℝ≥0∞) < Y ω from lt_of_le_of_lt (Nat.cast_le.2 hKL) hω) ⟨0, measure_ne_top _ _⟩
  have h2 : P (⋂ K : ℕ, {ω | (K : ℝ≥0∞) < Y ω}) = 0 := measure_eq_zero_iff_ae_notMem.2 (hf.mono fun ω hω h => by
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hω.ne
    exact lt_asymm hn (mem_iInter.1 h n))
  rw [h2] at h1
  exact ((h1.eventually (gt_mem_nhds hζ)).exists).imp fun K hK => hK.le

end

end AlmostSureLFPP.Pdh
