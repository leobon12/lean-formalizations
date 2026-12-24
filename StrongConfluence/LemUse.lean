import StrongConfluence.LemMain
import StrongConfluence.TktShell

/-!
# Locality of the stripped structure, corollaries: distances of compact sets, crossings

* `setDist_code`: `(w𝓛_r)^{[F]}(A,B)`, `A, B ⊆ F` compact, is a Borel function of the code. `setDist_local`: it is a function of the noise in `𝒲(F,r)`.
* `cross_local`: the same for `Cross` of the closed shell `z + sA(a,b)`, for the metric `𝓛_r` (bad cells of the lower bound for crossings).
* `code_local_all`: countably many `(F_i, w_i, r_i)` together.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge StrongConfluence.Noi StrongConfluence.Nrm
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Lem

variable {d : ℕ}

theorem setDist_code {F : Closeds (Space d)} {A B : Set (Space d)} (hA : A ⊆ F) (hB : B ⊆ F) {E : ExtMetric (Space d)} (h : ∀ x : F × F, code F E x = intDist E F x.1 x.2) :
    intSetDist E F A B = ⨅ x ∈ (Prod.map Subtype.val Subtype.val ⁻¹' (A ×ˢ B) : Set (F × F)), code F E x := by
  refine le_antisymm (le_iInf₂ fun x hx => ?_) (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
  · rw [h]; exact iInf₂_le_of_le (x.1 : Space d) hx.1 (iInf₂_le (x.2 : Space d) hx.2)
  · exact (iInf₂_le ((⟨x, hA hx⟩, ⟨y, hB hy⟩) : F × F) ⟨hx, hy⟩).trans (h _).le

theorem isCompact_pair (F : Closeds (Space d)) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) : IsCompact (Prod.map Subtype.val Subtype.val ⁻¹' (A ×ˢ B) : Set (F × F)) :=
  (F.isClosed.isClosedEmbedding_subtypeVal.prodMap F.isClosed.isClosedEmbedding_subtypeVal).isCompact_preimage (hA.prod hB)

variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

theorem setDist_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) {r : ℝ} (hr : 0 < r) {F A B : Set (Space d)} (hF : IsCompact F) (hA : IsCompact A) (hB : IsCompact B)
    (hAF : A ⊆ F) (hBF : B ⊆ F) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    ∃ G : Ω → ℝ≥0∞, Measurable[noiseBlockSigma P S.W (region c F r)] G ∧ ∀ᵐ ω ∂P, intSetDist (weylMet (strip ξ q ρ D S r ω) w) F A B = G ω := by
  let F' : Closeds (Space d) := ⟨F, hF.isClosed⟩
  obtain ⟨G, h1, h2⟩ := code_local hd hD hc S hr (F := F') hF hw hpos
  refine ⟨_, (measurable_infOn (isCompact_pair F' hA hB)).comp h1, ?_⟩
  filter_upwards [h2, code_strip_apply hD S hr (F := F') hF hw hpos] with ω h3 h4
  change _ = ⨅ x ∈ _, G ω x
  rw [← h3]; exact setDist_code (F := F') hAF hBF h4

/-- the crossing cost of the closed shell `z + sA(a,b)` for `𝓛_r` -/
theorem cross_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) {r : ℝ} (hr : 0 < r) (z : Space d) {s a b : ℝ} (hs : 0 < s) (hab : a ≤ b) :
    ∃ G : Ω → ℝ≥0∞, Measurable[noiseBlockSigma P S.W (region c (Nrm.cshl z s a b) r)] G ∧ ∀ᵐ ω ∂P, Tkt.shCross (strip ξ q ρ D S r ω) z s a b = G ω := by
  have h1 : ∀ x : Space d, (0 : ℝ) < (fun _ => 1) x := fun _ => one_pos
  have hC := fun a b => isCompact_cshl z s a b
  obtain ⟨G, h2, h3⟩ := setDist_local hd hD hc S hr (hC a b) (hC a a) (hC b b) (cshl_mono z hs.le le_rfl hab) (cshl_mono z hs.le hab le_rfl) (w := fun _ => 1) continuous_const h1
  refine ⟨G, h2, ?_⟩
  filter_upwards [h3, strip_reg hD S hr] with ω h4 h5
  rw [← h4]
  exact iInf_congr fun x => iInf_congr fun _ => iInf_congr fun y => iInf_congr fun _ => (strip_one S h5 x y).symm

/-- countably many `(F_i, w_i, r_i)` at once, `V ⊇ 𝒲(F_i,r_i)` -/
theorem code_local_all (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) {ι : Type*} [Countable ι] {r : ι → ℝ} (hr : ∀ i, 0 < r i) {F : ι → Closeds (Space d)}
    (hF : ∀ i, IsCompact (F i : Set (Space d))) {w : ι → Space d → ℝ} (hw : ∀ i, Continuous (w i)) (hpos : ∀ i x, 0 < w i x) {V : Set (ℝ × Space d)} (hV : ∀ i, region c (F i) (r i) ⊆ V) :
    ∃ G : Ω → (i : ι) → LSCOn (F i), Measurable[noiseBlockSigma P S.W V] G ∧ ∀ᵐ ω ∂P, ∀ i, code (F i) (weylMet (strip ξ q ρ D S (r i) ω) (w i)) = G ω i := by
  choose G h1 h2 using fun i => code_local hd hD hc S (hr i) (hF i) (hw i) (hpos i)
  exact ⟨fun ω i => G i ω, (@measurable_pi_iff _ _ _ (noiseBlockSigma P S.W V) _ _).2 fun i => (h1 i).mono (NonposCharge.Proofs.Sys.noise_mono (hV i)) le_rfl, ae_all_iff.2 h2⟩

end StrongConfluence.Lem
