import StrongConfluence.ScaLaw
import StrongConfluence.TktShell
import NonposCharge.Proofs.S11WinD

/-!
# The scale invariance of the stripped structure, part 3: shells, crossing costs, two changes of coordinates (forms for the lower bound for crossings and the mesh)

* `shell_zoom`: `Cross` and `Succ` in `𝓛_{rs}` in the coordinates `z + r·`, on one event for all shells; `strip_zoom_zoom`: the coordinates `(z + ry) + rs·` in two steps (levels `k` and `k + 1`).
* `setInf`: the distance of two closed sets in `F` as a Borel function of the code on `F`.
* `cross_local`: `Cross(z + s·A(a,b))` in `𝓛_t` is almost surely a function of the noise in `𝒲(z + s·Ā(a,b), t)`; `aemeasurable_cross`.
* **`law_cross`**: the costs of countably many shells `(z + r y_i) + r s_i·A(a_i,b_i)` in `𝓛_{r t_i}`, jointly with the noise `W^{z,r}`: the law does not depend on `(z,r)`. **`prob_cross`**: one shell in its own unit (the marks of 3.1).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem
open AllChargeCovariance hiding intDist
open StrongConfluence.Tkt (shCross ShSucc)
open scoped ENNReal

namespace StrongConfluence.Sca.Crs

variable {d : ℕ}

/-! ### Distances of sets from the code -/

/-- the distance of `A` and `B` from the code on `F` -/
def setInf {F : Closeds (Space d)} (A B : Set (Space d)) (f : LSCOn F) : ℝ≥0∞ := ⨅ p ∈ {p : F × F | (p.1 : Space d) ∈ A ∧ (p.2 : Space d) ∈ B}, f p

theorem measurable_setInf {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) {A B : Set (Space d)} (hA : IsClosed A) (hB : IsClosed B) : Measurable (setInf (F := F) A B) := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF
  exact measurable_infOn ((hA.preimage (continuous_subtype_val.comp continuous_fst)).inter (hB.preimage (continuous_subtype_val.comp continuous_snd))).isCompact

theorem setInf_eq {F : Closeds (Space d)} {A B : Set (Space d)} (hA : A ⊆ F) (hB : B ⊆ F) {E : ExtMetric (Space d)} {f : LSCOn F} (h : ∀ x : F × F, f x = intDist E F x.1 x.2) :
    setInf A B f = intSetDist E F A B := by
  refine le_antisymm (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_) (le_iInf₂ fun p hp => ?_)
  · exact (iInf₂_le (⟨x, hA hx⟩, ⟨y, hB hy⟩) ⟨hx, hy⟩).trans (h _).le
  · rw [h]; exact (iInf₂_le (p.1 : Space d) hp.1).trans (iInf₂_le (p.2 : Space d) hp.2)

/-- the closed shell -/
def csh (z : Space d) (s a b : ℝ) : Closeds (Space d) := ⟨cshl z s a b, isClosed_cshl z s a b⟩

/-- the crossing cost from the code on the closed shell -/
def crossOf (z : Space d) (s a b : ℝ) : LSCOn (csh z s a b) → ℝ≥0∞ := setInf (cshl z s a a) (cshl z s b b)

theorem measurable_crossOf (z : Space d) (s a b : ℝ) : Measurable (crossOf z s a b) := measurable_setInf (isCompact_cshl z s a b) (isClosed_cshl _ _ _ _) (isClosed_cshl _ _ _ _)

variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'}
  {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-! ### One realization -/

/-- **crossings and successful shells in the coordinates `z + r·`**, all shells at once -/
theorem shell_zoom (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z : Space d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∀ᵐ ω ∂P, ∀ (y : Space d) (t a b : ℝ), shCross (strip ξ q ρ D S (r * s) ω) (z + r • y) (r * t) a b = shCross (strip ξ q ρ D (zoom S z hr) s ω) y t a b ∧
      ∀ C, ShSucc (strip ξ q ρ D S (r * s) ω) (z + r • y) (r * t) a b C ↔ ShSucc (strip ξ q ρ D (zoom S z hr) s ω) y t a b C :=
  (strip_zoom hD S z hr hs).mono fun ω h y t a b => by
    rw [h]
    generalize strip ξ q ρ D S (r * s) ω = E
    have h1 := Tkt.shCross_affMet (D := E) (c := 1) (r := ⟨r, hr⟩) (z := z) y t a b
    rw [Positive.val_one, ENNReal.ofReal_one, one_mul] at h1
    exact ⟨h1.symm, fun C => (Tkt.shSucc_affMet_iff (D := E) (c := 1) (r := ⟨r, hr⟩) (z := z) y t a b).symm⟩

/-- **two changes of coordinates**: the structure in the coordinates `(z + ry) + rs·` from the one in the coordinates `z + r·` -/
theorem strip_zoom_zoom (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z y : Space d) {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ ω ∂P, strip ξ q ρ D (zoom S (z + r • y) (mul_pos hr hs)) t ω = affMet 1 ⟨s, hs⟩ y (strip ξ q ρ D (zoom S z hr) (s * t) ω) := by
  filter_upwards [strip_zoom hD S z hr (mul_pos hs ht), strip_zoom hD S (z + r • y) (mul_pos hr hs) ht] with ω h1 h2
  rw [h1, h2, NonposCharge.Proofs.Win.affMet_affMet', one_mul, mul_assoc r s t]; rfl

/-! ### Measurability -/

theorem cross_eq (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z : Space d) {s t a b : ℝ} (hs : 0 < s) (ht : 0 < t) (hab : a ≤ b) :
    ∀ᵐ ω ∂P, shCross (strip ξ q ρ D S t ω) z s a b = crossOf z s a b (code (csh z s a b) (strip ξ q ρ D S t ω)) := by
  have h1 : ∀ x : Space d, (0 : ℝ) < (fun _ => 1) x := fun _ => one_pos
  filter_upwards [code_strip_apply hD S ht (F := csh z s a b) (isCompact_cshl z s a b) (w := fun _ => 1) continuous_const h1, strip_reg hD S ht] with ω h2 h3
  have h4 : weylMet (strip ξ q ρ D S t ω) (fun _ => 1) = strip ξ q ρ D S t ω := (NonposCharge.Proofs.Nor.weylMet_const h3 1).trans (NonposCharge.Proofs.Nor.smulMet_one _)
  rw [h4] at h2
  exact (setInf_eq (cshl_mono z hs.le le_rfl hab) (cshl_mono z hs.le hab le_rfl) h2).symm

/-- **Finite range**: the crossing cost of `z + s·A(a,b)` in `𝓛_t` is a function of the noise in `𝒲(z + s·Ā(a,b), t)`. -/
theorem cross_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (z : Space d) {s t a b : ℝ} (hs : 0 < s) (ht : 0 < t) (hab : a ≤ b) :
    ∃ G : Ω → ℝ≥0∞, Measurable[noiseBlockSigma P S.W (region c (cshl z s a b) t)] G ∧ ∀ᵐ ω ∂P, shCross (strip ξ q ρ D S t ω) z s a b = G ω := by
  obtain ⟨G, hG, h⟩ := code_local_one hd hD hc S ht (F := csh z s a b) (isCompact_cshl z s a b)
  refine ⟨_, (measurable_crossOf z s a b).comp hG, ?_⟩
  filter_upwards [h, cross_eq hD S z hs ht hab] with ω h1 h2
  rw [h2, h1]; rfl

/-! ### The law -/

variable {ι : Type*} [Countable ι]

/-- any two setups with the same kernel -/
theorem law_cross_setup (hD : IsExponentialMetric ξ q ρ D) (y : ι → Space d) {s t a b : ι → ℝ} (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hab : ∀ i, a i ≤ b i) (S : Setup K P) (S' : Setup K P') :
    AEMeasurable (fun ω => (all S ω, fun i => shCross (strip ξ q ρ D S (t i) ω) (y i) (s i) (a i) (b i))) P ∧
    P.map (fun ω => (all S ω, fun i => shCross (strip ξ q ρ D S (t i) ω) (y i) (s i) (a i) (b i))) = P'.map fun ω => (all S' ω, fun i => shCross (strip ξ q ρ D S' (t i) ω) (y i) (s i) (a i) (b i)) := by
  let F : ι → Closeds (Space d) := fun i => csh (y i) (s i) (a i) (b i)
  let G : (All d × ∀ i, LSCOn (F i)) → All d × (ι → ℝ≥0∞) := fun p => (p.1, fun i => crossOf (y i) (s i) (a i) (b i) (p.2 i))
  have hG : Measurable G := measurable_fst.prodMk (measurable_pi_iff.2 fun i => (measurable_crossOf (y i) (s i) (a i) (b i)).comp ((measurable_pi_apply i).comp measurable_snd))
  have hl := fun {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) => law_strip (fun i => isCompact_cshl (y i) (s i) (a i) (b i)) (F := F) (w := fun _ _ => 1) (fun _ => continuous_const) (fun _ _ => one_pos) ht hD S S'
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), (fun ω => (all S ω, fun i => shCross (strip ξ q ρ D S (t i) ω) (y i) (s i) (a i) (b i))) =ᵐ[P]
      G ∘ fun ω => (all S ω, pack ξ q ρ D F (fun _ _ => 1) t S ω) := fun {Ω _ P} S => by
    filter_upwards [ae_all_iff.2 fun i => cross_eq hD S (y i) (hs i) (ht i) (hab i), ae_all_iff.2 fun i => strip_reg hD S (ht i)] with ω h h'
    refine Prod.ext rfl (funext fun i => (h i).trans ?_)
    have h4 : weylMet (strip ξ q ρ D S (t i) ω) (fun _ => 1) = strip ξ q ρ D S (t i) ω := (NonposCharge.Proofs.Nor.weylMet_const (h' i) 1).trans (NonposCharge.Proofs.Nor.smulMet_one _)
    change _ = crossOf (y i) (s i) (a i) (b i) (code (F i) (weylMet (strip ξ q ρ D S (t i) ω) fun _ => 1))
    rw [h4]
  refine ⟨(hG.comp_aemeasurable (hl S).1).congr (key S).symm, ?_⟩
  rw [Measure.map_congr (key S), Measure.map_congr (key S'), ← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable (hl S).1, ← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable (hl S').1, (hl S).2]

theorem aemeasurable_cross (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z : Space d) {s t a b : ℝ} (hs : 0 < s) (ht : 0 < t) (hab : a ≤ b) : AEMeasurable (fun ω => shCross (strip ξ q ρ D S t ω) z s a b) P :=
  ((measurable_pi_apply ()).comp measurable_snd).comp_aemeasurable (law_cross_setup hD (fun _ : Unit => z) (fun _ => hs) (fun _ => ht) (fun _ => hab) S S).1

/-- **The joint law of the noise `W^{z,r}` and of countably many crossing costs, placed relative to `z + r·`, does not depend on `(z,r)`.** -/
theorem law_cross (hD : IsExponentialMetric ξ q ρ D) (y : ι → Space d) {s t a b : ι → ℝ} (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hab : ∀ i, a i ≤ b i) (S : Setup K P) (S' : Setup K P') (z : Space d) {r : ℝ} (hr : 0 < r) :
    P.map (fun ω => (all (zoom S z hr) ω, fun i => shCross (strip ξ q ρ D S (r * t i) ω) (z + r • y i) (r * s i) (a i) (b i))) =
      P'.map fun ω => (all S' ω, fun i => shCross (strip ξ q ρ D S' (t i) ω) (y i) (s i) (a i) (b i)) := by
  rw [← (law_cross_setup hD y hs ht hab (zoom S z hr) S').2]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 fun i => shell_zoom hD S z hr (ht i)] with ω h using Prod.ext rfl (funext fun i => (h i (y i) (s i) (a i) (b i)).1)

/-- **One shell in its own unit** (3.1: the law of the mark of a site depends neither on the site nor on the level). -/
theorem prob_cross (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (S' : Setup K P') (z : Space d) {r a b : ℝ} (hr : 0 < r) (hab : a ≤ b) {A : Set ℝ≥0∞} (hA : MeasurableSet A) :
    P {ω | shCross (strip ξ q ρ D S r ω) z r a b ∈ A} = P' {ω | shCross (strip ξ q ρ D S' 1 ω) 0 1 a b ∈ A} := by
  have h0 := aemeasurable_cross hD (zoom S z hr) 0 one_pos one_pos hab
  have h1 : P {ω | shCross (strip ξ q ρ D S r ω) z r a b ∈ A} = P {ω | shCross (strip ξ q ρ D (zoom S z hr) 1 ω) 0 1 a b ∈ A} := by
    refine measure_congr ((shell_zoom hD S z hr one_pos).mono fun ω h => ?_)
    have h2 := (h 0 1 a b).1
    rw [mul_one, smul_zero, add_zero] at h2
    change (_ ∈ A) = (_ ∈ A); rw [h2]
  have h2 := congrArg (fun μ => μ {p : All d × (Unit → ℝ≥0∞) | p.2 () ∈ A}) (law_cross_setup hD (fun _ : Unit => 0) (fun _ => one_pos) (fun _ => one_pos) (fun _ => hab) (zoom S z hr) S').2
  have hA' : MeasurableSet {p : All d × (Unit → ℝ≥0∞) | p.2 () ∈ A} := ((measurable_pi_apply ()).comp measurable_snd) hA
  rw [Measure.map_apply_of_aemeasurable (law_cross_setup hD (fun _ : Unit => 0) (fun _ => one_pos) (fun _ => one_pos) (fun _ => hab) (zoom S z hr) S').1 hA',
    Measure.map_apply_of_aemeasurable (law_cross_setup hD (fun _ : Unit => 0) (fun _ => one_pos) (fun _ => one_pos) (fun _ => hab) S' S').1 hA'] at h2
  exact h1.trans h2

end StrongConfluence.Sca.Crs
