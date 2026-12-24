import AlmostSureLFPP.RwsJnt
import NonposCharge.Proofs.S14Sys

/-!
# C7: components of a row, and joint limits of the metrics and of the tilted metrics

`IsCpt S₀ ξ e k`: `e n j` is a random metric (a function of the noise), the member of depth `j` steps above the member `n`; `k n j` is the ratio of units. The properties: it is a function of the noise at `u ≤ 1`; a smooth shift of the noise gives the weight `e^{ξ f_n}`, `f_n → Tv`;
the zoom of `e n 0` with a field `g_n → H_j` is `e n j` of the scaled noise; the tilted metric in `U` is a function of the noise near `U` at `u ≤ 2^{-j}`. Both `D` (constant in `n`) and the cutoff metrics have these properties.
`IsSch`: two components, the limits of their laws, and the conclusion of C6 about these limits. `exists_joint`: joint limits.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl NonposCharge.Proofs.S10Lim
open scoped NNReal ENNReal unitInterval BoundedContinuousFunction

namespace AlmostSureLFPP.Rws
variable {d : ℕ}

/-- the exponent of the weight in `zoomMet` -/
def wt (ξ : ℝ) (j : ℕ) (κ : PosReal) (g : C(Space d, ℝ)) : C(Space d, ℝ) := ξ • shC ξ j κ g

theorem continuous_wt (ξ : ℝ) (j : ℕ) : Continuous fun q : PosReal × C(Space d, ℝ) => wt ξ j q.1 q.2 := (continuous_shC ξ j).const_smul ξ

theorem tendsto_two {A B C ι : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] {F : A → B → C} (hF : Continuous fun q : A × B => F q.1 q.2) {l : Filter ι} {u : ι → A} {v : ι → B} {a : A} {b : B}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) : Tendsto (fun n => F (u n) (v n)) l (𝓝 (F a b)) := (hF.tendsto (a, b)).comp (hu.prodMk_nhds hv)

theorem tendsto_wt (ξ : ℝ) (j : ℕ) {k : ℕ → PosReal} {κ : PosReal} (hk : Tendsto k atTop (𝓝 κ)) {f : ℕ → C(Space d, ℝ)} {f₀ : C(Space d, ℝ)} (hf : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun n => wt ξ j (k n) (f n)) atTop (𝓝 (wt ξ j κ f₀)) := tendsto_two (F := wt ξ j) (continuous_wt ξ j) hk hf

theorem zoomMet_wt {ξ : ℝ} (hξ : 0 < ξ) (κ : PosReal) (f : C(Space d, ℝ)) (z : Space d) (j : ℕ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    zoomMet ξ κ f z j D = affMet 1 (rat (-(j : ℤ))) z (weylMet D (ew (wt ξ j κ f))) := zoomMet_eq_tilt hξ κ f z j hD

theorem fam_zoom {ξ : ℝ} (hξ : 0 < ξ) (κ : PosReal) (f : C(Space d, ℝ)) {z : Space d} (hz : IsDyadic z) (j : ℕ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    (zoomMet ξ κ f z j D).fam = pullFam (-(j : ℤ)) hz (weylMet D (ew (wt ξ j κ f))).fam := by
  rw [zoomMet_wt hξ κ f z j hD, fam_affMet_one _ hz (weylMet_isLocallyRegular hD (ew_cont _) (ew_pos _))]

variable [NeZero d] {K : NoiseKernel d} {γ : Measure (Noise d)}

/-- one of the two metrics of the rows -/
structure IsCpt (S₀ : Setup K γ) (ξ : ℝ) (e : ℕ → ℕ → Noise d → ExtMetric (Space d)) (k : ℕ → ℕ → PosReal) : Prop where
  reg : ∀ n j w, IsLocallyRegular (e n j w)
  low : ∀ n j, Measurable[noiseBlockSigma γ S₀.W (lowS d)] fun w => (e n j w).fam
  shift : ∀ v : TestNoise d, ∃ f : ℕ → C(Space d, ℝ), Tendsto f atTop (𝓝 (TC v K)) ∧ ∀ᶠ n in atTop, ∀ᵐ w ∂γ, e n 0 (shiftNoise v.toL2 w) = weylMet (e n 0 w) (ew (ξ • f n))
  zoom : ∀ j : ℕ, ∃ g : ℕ → Noise d → C(Space d, ℝ), (∀ n, Measurable (g n)) ∧ (∀ᵐ w ∂γ, Tendsto (fun n => g n w) atTop (𝓝 (S₀.sharp j w))) ∧
    (∀ z, IsDyadic z → ∀ᶠ n in atTop, ∀ᵐ w ∂γ, zoomMet ξ (k n j) (g n w) z j (e n 0 w) = e n j (noiseR (simN z j) w)) ∧
    ∀ (R : ℝ), IsKernelRadius K R → ∀ (U : Set (Space d)), IsOpen U → Bornology.IsBounded U → ∀ F : Polycube d, (F : Set (Space d)) ⊆ U →
      ∀ᶠ n in atTop, Measurable[noiseBlockSigma γ S₀.W (noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))] fun w => (weylMet (e n 0 w) (ew (wt ξ j (k n j) (g n w)))).fam F

/-- `(D^F, E^F)` -/
def pr (e₁ e₂ : ℕ → ℕ → Noise d → ExtMetric (Space d)) (n j : ℕ) (w : Noise d) : FamLSC d × FamLSC d := ((e₁ n j w).fam, (e₂ n j w).fam)

/-- two components and the limits of their laws -/
structure IsSch (S₀ : Setup K γ) (ξ : ℝ) (e₁ e₂ : ℕ → ℕ → Noise d → ExtMetric (Space d)) (k₁ k₂ : ℕ → ℕ → PosReal) (κ₁ κ₂ : ℕ → PosReal) (ν : ℕ → NoiseLaw d (FamLSC d × FamLSC d)) : Prop where
  W : S₀.W = fun v w => w v
  c₁ : IsCpt S₀ ξ e₁ k₁
  c₂ : IsCpt S₀ ξ e₂ k₂
  t₁ : ∀ j, Tendsto (fun n => k₁ n j) atTop (𝓝 (κ₁ j))
  t₂ : ∀ j, Tendsto (fun n => k₂ n j) atTop (𝓝 (κ₂ j))
  lim : ∀ j, Tendsto (fun n => S₀.lawWith (pr e₁ e₂ n j)) atTop (𝓝 (ν j))
  lo : ∀ j, ∀ᵐ p ∂(ν j).toMeasure, LimO p.2.1 ∧ LimO p.2.2

theorem IsCpt.meas {S₀ : Setup K γ} {ξ : ℝ} {e : ℕ → ℕ → Noise d → ExtMetric (Space d)} {k : ℕ → ℕ → PosReal} (h : IsCpt S₀ ξ e k) (n j : ℕ) : Measurable fun w => (e n j w).fam :=
  (h.low n j).mono (wnsComplete_le _ _) le_rfl

omit [NeZero d] in
/-- tilted regular metrics are measurable (everywhere, not only almost everywhere) -/
theorem measurable_weyl {Y : Type*} [MeasurableSpace Y] {D : Y → ExtMetric (Space d)} (hr : ∀ y, IsLocallyRegular (D y)) (hD : Measurable fun y => (D y).fam) {f : Y → C(Space d, ℝ)} (hf : Measurable f) :
    Measurable fun y => (weylMet (D y) (ew (f y))).fam := by
  let s : Y → Win.PairT d := fun y => ⟨(f y, D y), hr y⟩
  have hs : Measurable[_, MeasurableSpace.comap Win.datT inferInstance] s :=
    measurable_comap_iff.2 (hf.prodMk ((Sys.measurable_famO univ).comp (measurable_extMetric_of_regular hr hD)))
  have h := (Win.measurable_tilt_datT (d := d) zero_le_one).comp hs
  have e : (fun y => (weylMet (D y) (ew (f y))).fam) = (fun s : Win.PairT d => (tiltMet 1 s.1.1 s.1.2).fam) ∘ s := funext fun y => by
    change _ = (weylMet (D y) fun x => Real.exp (1 * f y x)).fam
    simp only [one_mul]; rfl
  rw [e]; exact h

theorem noiseLaw_self {S₀ : Setup K γ} (hW : S₀.W = fun v w => w v) : noiseLaw S₀ = γ := by
  rw [noiseLaw, hW]; exact Measure.map_id

theorem lawWith_self {S₀ : Setup K γ} (hW : S₀.W = fun v w => w v) {E : Type*} [MeasurableSpace E] (f : Noise d → E) : (S₀.lawWith f).toMeasure = γ.map fun w => (w, f w) := by
  rw [Setup.lawWith, hW]

theorem noise_sim {S₀ : Setup K γ} (hW : S₀.W = fun v w => w v) (z : Space d) (j : ℕ) : γ.map (noiseR (simN z j)) = γ := by
  have h := Sys14.noiseLaw_sim S₀ z j
  rwa [noiseLaw_self hW] at h

end AlmostSureLFPP.Rws
