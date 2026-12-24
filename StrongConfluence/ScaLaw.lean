import StrongConfluence.ScaZoom
import StrongConfluence.LemMain

/-!
# The scale invariance of the stripped structure, part 2: the law of the stripped structure does not depend on `(z,r)`

`all S ω = (W, h, (H_r)_r, (X_r)_r)` is the noise with all its fields (the noise set-up); `pack F w s S ω` is the family of codes of `(w_i 𝓛_{s_i})^{[F_i]}`, `i ∈ ι`, `ι` countable: finitely or countably many relative scales `s_i`, and any
compact sets `F_i`, so also any relative positions.

* `law_all_nrm`: `(W, h, H, X, D(h))` has the same law for any two setups with the same kernel; `law_eq` for its Borel functions.
* `law_strip`: the same for `(W, h, H, X, pack)`.
* **`law_zoom`**: `(W^{z,r}, h^{z,r}, …)` jointly with the codes of `(u,v) ↦ (w_i 𝓛_{r s_i}(z+r·))^{[F_i]}(u,v)` has the same law as for `z = 0`, `r = 1`. `zoom_code_apply`: these codes have the values `𝓛_{r s_i}^{[z+rF_i]}(z+ru, z+rv)`.
* `apply_eq_iInf`: the distance without constraint is the infimum over the balls `F = closedBall 0 n`, so it is a Borel function of countably many codes.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem
open NonposCharge.Proofs (affE affMet_intDist)
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Sca

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

theorem all_nrm (hD : IsExponentialMetric ξ q ρ D) (K : NoiseKernel d) : ∃ ν : All d → All d × LSCMetric (Space d), Measurable ν ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, (all S ω, nrm ξ ρ D (field S ω)) = ν (all S ω) := by
  obtain ⟨ν, h1, h2⟩ := exists_version hD K
  exact ⟨fun p => (p, ν p.2.1), measurable_id.prodMk (h1.comp measurable_snd.fst), fun S => (h2 S).mono fun ω h => Prod.ext rfl h⟩

theorem aemeasurable_all_nrm (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) : AEMeasurable (fun ω => (all S ω, nrm ξ ρ D (field S ω))) P := by
  obtain ⟨ν, h1, h2⟩ := all_nrm hD K
  exact ⟨_, h1.comp (measurable_all S), h2 S⟩

/-- **The joint law of the noise, the fields and the metric is the same for any two setups.** -/
theorem law_all_nrm (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (S' : Setup K P') :
    P.map (fun ω => (all S ω, nrm ξ ρ D (field S ω))) = P'.map fun ω => (all S' ω, nrm ξ ρ D (field S' ω)) := by
  obtain ⟨ν, h1, h2⟩ := all_nrm hD K
  rw [Measure.map_congr (h2 S), Measure.map_congr (h2 S'), ← Function.comp_def ν, ← Function.comp_def ν, ← Measure.map_map h1 (measurable_all S), ← Measure.map_map h1 (measurable_all S'), map_all_eq S S']

/-- the same for Borel functions of them, up to null sets -/
theorem law_eq (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (S' : Setup K P') {Y : Type*} [MeasurableSpace Y] {Φ : All d × LSCMetric (Space d) → Y} (hΦ : Measurable Φ) {Z : Ω → Y} {Z' : Ω' → Y}
    (hZ : ∀ᵐ ω ∂P, Z ω = Φ (all S ω, nrm ξ ρ D (field S ω))) (hZ' : ∀ᵐ ω ∂P', Z' ω = Φ (all S' ω, nrm ξ ρ D (field S' ω))) : AEMeasurable Z P ∧ P.map Z = P'.map Z' := by
  have h := aemeasurable_all_nrm hD S
  have h' := aemeasurable_all_nrm hD S'
  refine ⟨(hΦ.comp_aemeasurable h).congr (hZ.mono fun _ h => h.symm), ?_⟩
  rw [Measure.map_congr hZ, Measure.map_congr hZ']
  have e := congrArg (Measure.map Φ) (law_all_nrm hD S S')
  rwa [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable h, AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable h'] at e

/-! ### The family of codes -/

variable {ι : Type*}

/-- the codes of `(w_i 𝓛_{s_i})^{[F_i]}` -/
def pack (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (F : ι → Closeds (Space d)) (w : ι → Space d → ℝ) (s : ι → ℝ) (S : Setup K P) (ω : Ω) : (i : ι) → LSCOn (F i) :=
  fun i => code (F i) (weylMet (strip ξ q ρ D S (s i) ω) (w i))

variable {F : ι → Closeds (Space d)} (hF : ∀ i, IsCompact (F i : Set (Space d))) {w : ι → Space d → ℝ} (hw : ∀ i, Continuous (w i)) (hpos : ∀ i x, 0 < w i x) {s : ι → ℝ} (hs : ∀ i, 0 < s i)

include hF hw hpos hs

/-- **The joint law of the noise, the fields and the stripped structures is the same for any two setups with the same kernel**; any family `ι`. -/
theorem law_strip (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (S' : Setup K P') : AEMeasurable (fun ω => (all S ω, pack ξ q ρ D F w s S ω)) P ∧
    P.map (fun ω => (all S ω, pack ξ q ρ D F w s S ω)) = P'.map fun ω => (all S' ω, pack ξ q ρ D F w s S' ω) := by
  let Φ : All d × LSCMetric (Space d) → All d × ((i : ι) → LSCOn (F i)) := fun p => (p.1, fun i => wcode (F i) (p.2, lw ξ q (s i) (lg (hw i) (hpos i)) (p.1.2.2.1 ⟨s i, hs i⟩)))
  have hΦ : Measurable Φ := measurable_fst.prodMk (measurable_pi_iff.2 fun i => (measurable_wcode (hF i)).comp (measurable_snd.prodMk
    ((continuous_lw ξ q (s i) _).measurable.comp ((measurable_pi_apply (⟨s i, hs i⟩ : PositiveQMetric.Scale)).comp measurable_fst.snd.snd.fst))))
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, (all S ω, pack ξ q ρ D F w s S ω) = Φ (all S ω, nrm ξ ρ D (field S ω)) := fun S =>
    (nrm_reg hD S).mono fun ω h => Prod.ext rfl (funext fun i => code_strip S (hs i) (F i) (hw i) (hpos i) h)
  exact law_eq hD S S' hΦ (key S) (key S')

/-- **Scale invariance of the stripped structure.** The noise `W^{z,r}` with its fields, jointly with the codes on `F_i` of the metrics `w_i·𝓛_{r s_i}(z + r·, z + r·)`, has the same law as for `z = 0`, `r = 1`. -/
theorem law_zoom [Countable ι] (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z : Space d) {r : ℝ} (hr : 0 < r) :
    AEMeasurable (fun ω => (all (zoom S z hr) ω, fun i => code (F i) (weylMet (affMet 1 ⟨r, hr⟩ z (strip ξ q ρ D S (r * s i) ω)) (w i)))) P ∧
    P.map (fun ω => (all (zoom S z hr) ω, fun i => code (F i) (weylMet (affMet 1 ⟨r, hr⟩ z (strip ξ q ρ D S (r * s i) ω)) (w i)))) =
      P.map fun ω => (all S ω, fun i => code (F i) (weylMet (strip ξ q ρ D S (s i) ω) (w i))) := by
  have h := law_strip hF hw hpos hs hD (zoom S z hr) S
  have e : (fun ω => (all (zoom S z hr) ω, pack ξ q ρ D F w s (zoom S z hr) ω)) =ᵐ[P] fun ω => (all (zoom S z hr) ω, fun i => code (F i) (weylMet (affMet 1 ⟨r, hr⟩ z (strip ξ q ρ D S (r * s i) ω)) (w i))) := by
    filter_upwards [ae_all_iff.2 fun i => strip_zoom hD S z hr (hs i)] with ω h1
    refine Prod.ext rfl (funext fun i => ?_)
    change code (F i) (weylMet (strip ξ q ρ D (zoom S z hr) (s i) ω) (w i)) = _
    rw [h1 i]
  exact ⟨h.1.congr e, (Measure.map_congr e).symm.trans h.2⟩

omit hF hw hpos hs in
/-- **The values of these codes**: `(w·𝓛_{rs})^{[z+rF]}(z+ru, z+rv)`, the weight in the coordinates `z + r·`. -/
theorem zoom_code_apply (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z : Space d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) :
    ∀ᵐ ω ∂P, ∀ x : F × F, code F (affMet 1 ⟨r, hr⟩ z (strip ξ q ρ D S (r * s) ω)) x =
      intDist (strip ξ q ρ D S (r * s) ω) ((fun x => z + r • x) '' F) (z + r • (x.1 : Space d)) (z + r • (x.2 : Space d)) := by
  have h1 : ∀ x : Space d, (0 : ℝ) < (fun _ => 1) x := fun _ => one_pos
  filter_upwards [code_strip_apply hD (zoom S z hr) hs hF (w := fun _ => 1) continuous_const h1, strip_zoom hD S z hr hs, strip_reg hD (zoom S z hr) hs] with ω h2 h3 h4 x
  have h5 : Tkt.inMet (weylMet (strip ξ q ρ D (zoom S z hr) s ω) fun _ => 1) F = Tkt.inMet (strip ξ q ρ D (zoom S z hr) s ω) F := Tkt.inMet_weylMet_of_eq_one h4 continuous_const h1 fun _ _ => rfl
  have h6 := h2 x
  rw [code_congr h5, intDist_congr h5, h3, affMet_intDist, Positive.val_one, ENNReal.ofReal_one, one_mul] at h6
  exact h6

omit [NeZero d] hF hw hpos hs in
/-- **The distance without constraint** is the infimum of the distances in the balls `closedBall 0 n`. -/
theorem apply_eq_iInf {E : ExtMetric (Space d)} (hE : Tkt.Reg E) (x y : Space d) : E (x, y) = ⨅ n : ℕ, intDist E (Metric.closedBall 0 n) x y := by
  refine le_antisymm (le_iInf fun n => Tkt.le_intDist) (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  have h1 : intDist E univ x y < a := by rwa [← Tkt.inMet_of_mem (mem_univ x), Tkt.inMet_univ hE.isLength]
  obtain ⟨l, Q, hl, -, h0, h2, h3, h4⟩ := NonposCharge.Proofs.exists_unit_path h1
  have hc : E.IsCurve Q 0 l := ⟨hl, (NonposCharge.Proofs.lip_iff.2 h4).continuousOn⟩
  have hlen : E.len Q 0 l ≤ ENNReal.ofReal l := by simpa using NonposCharge.Proofs.len_le_of_lip (NonposCharge.Proofs.lip_iff.2 h4)
  have hQ : ContinuousOn Q (Icc 0 l) := NonposCharge.Proofs.isCurve_continuousOn hE hc
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hQ).isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine (iInf_le _ n).trans (le_trans ?_ h3.le)
  have h5 := NonposCharge.Proofs.intDist_le_len (D := E) (U := Metric.closedBall 0 (n : ℝ)) hc fun t ht => mem_closedBall_zero_iff.2 ((hR _ (mem_image_of_mem _ ht)).trans hn)
  rw [h0, h2] at h5
  exact h5.trans hlen

end StrongConfluence.Sca
