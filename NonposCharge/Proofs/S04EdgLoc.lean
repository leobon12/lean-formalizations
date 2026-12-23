import NonposCharge.Proofs.S16TilAux
import NonposCharge.Proofs.S04Aco
import NonposCharge.Proofs.S02IndLocal

/-!
# Lemma 4.7 (`lem:edges`), second statement: locality of the cost of an edge

`measurable_edge`: the cost `D_{H_{k,t}}(X^k_z, X^{k'}_{z'}; C_ρ(z))` is measurable with respect to the noise which determines `H_{k,t}` and `H_{k',t}` near `z`, and the two uniform
variables. The fields are replaced by their compositions with the retraction to a ball which contains the cube; these depend on the local noise only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Function
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal Pointwise unitInterval

namespace NonposCharge.Proofs.S04Edg

variable {d : ℕ}

theorem dist_congr {ξ : ℝ} {f g : Space d → ℝ} {U : Set (Space d)} (h : EqOn f g U) (x y : Space d) :
    weightedDistanceIn ξ f U x y = weightedDistanceIn ξ g U x y := by
  unfold weightedDistanceIn
  exact iInf_congr fun Q => weightedLength_congr h Q.2.2

/-- The distance between two sampled points is a measurable function of the fields and of the uniform variables, for any `σ`-algebra on `Ω`. -/
theorem measurable_sampled_dist (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {O : Set (Space d)} (hO : IsCompact O) (hOc : Convex ℝ O) (hOi : (interior O).Nonempty)
    {Ω : Type*} [MeasurableSpace Ω] {a b : C(Space d, ℝ) → I → Space d} (ha : Measurable (uncurry a)) (hb : Measurable (uncurry b))
    (haO : ∀ f u, a f u ∈ O) (hbO : ∀ f u, b f u ∈ O) {f f' : Ω → C(Space d, ℝ)} {u u' : Ω → I} (hf : Measurable f) (hf' : Measurable f')
    (hu : Measurable u) (hu' : Measurable u') : Measurable fun ω => weightedDistanceIn ξ (f ω) O (a (f ω) (u ω)) (b (f' ω) (u' ω)) := by
  have hp : Measurable fun ω => a (f ω) (u ω) := ha.comp (hf.prodMk hu)
  have hp' : Measurable fun ω => b (f' ω) (u' ω) := hb.comp (hf'.prodMk hu')
  exact (measurable_dist_joint hd hξ hO hOc hOi).comp
    (hf.prodMk ((hp.subtype_mk (h := fun ω => haO _ _)).prodMk (hp'.subtype_mk (h := fun ω => hbO _ _))))

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `H_{s,t}(x)`, `|x - z| ≤ ρ`, `k ≤ s ≤ t`, is determined by the noise in `B(z, C 2^{-k}) × (2^{-t}, 2^{-k}]`, if `ρ + R_K 2^{-k} ≤ C 2^{-k}`. -/
theorem measurable_H_loc (S : Setup K P) {R : ℝ} (hR : IsKernelRadius K R) {k s t ρ q : ℝ} (hks : k ≤ s) (hst : s ≤ t) {z x : Space d}
    (hx : x ∈ Metric.closedBall z ρ) (hq : ρ + R * (2 : ℝ) ^ (-k) ≤ q) :
    Measurable[noiseBlockSigma P S.W (noiseBox {z} q ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-k)))] (S.H s t x) := by
  refine measurable_noiseBlockSigma (f := bandKer K s t x) (S.measurable_H hst x) ?_ ((S.band_le hst).ae_eq x)
  filter_upwards [bandKer_supported hR (mem_singleton x) s t] with p hp hpn
  refine hp fun hm => hpn ?_
  obtain ⟨⟨h1, h2⟩, a, ha, b, hb, hab⟩ := hm
  have hR0 : 0 ≤ R := zero_le_one.trans hR.1
  refine ⟨⟨h1, h2.trans (scale_le hks)⟩, z, rfl, p.2 - z, ?_, add_sub_cancel z p.2⟩
  rw [mem_singleton_iff] at ha
  subst ha
  rw [mem_closedBall_zero_iff] at hb ⊢
  rw [mem_closedBall_iff_norm] at hx
  have e : p.2 - z = (a - z) + b := by rw [← hab]; exact add_sub_right_comm a b z
  rw [e]
  have h3 := mul_le_mul_of_nonneg_left (scale_le hks) hR0
  linarith [norm_add_le (a - z) b]

/-- The field `H_{s,t}`, composed with the retraction to `B(z,ρ)`. -/
def retField (S : Setup K P) (z : Space d) {ρ : ℝ} (hρ : 0 < ρ) (s t : ℝ) (ω : Ω) : C(Space d, ℝ) :=
  (S.bandC s t ω).comp ⟨ballRetract z ρ, continuous_ballRetract z hρ⟩

theorem retField_eq (S : Setup K P) (z : Space d) {ρ : ℝ} (hρ : 0 < ρ) (s t : ℝ) (ω : Ω) :
    EqOn (S.bandC s t ω) (retField S z hρ s t ω) (Metric.closedBall z ρ) := fun x hx => by
  change _ = S.bandC s t ω (ballRetract z ρ x)
  rw [ballRetract_of_mem hρ hx]

theorem measurable_retField (S : Setup K P) {R : ℝ} (hR : IsKernelRadius K R) {k s t ρ q : ℝ} (hks : k ≤ s) (hst : s ≤ t) (z : Space d)
    (hρ : 0 < ρ) (hq : ρ + R * (2 : ℝ) ^ (-k) ≤ q) :
    Measurable[noiseBlockSigma P S.W (noiseBox {z} q ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-k)))] (retField S z hρ s t) := by
  refine (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (noiseBlockSigma P S.W _) _).2 fun x => ?_
  have he : (fun ω => retField S z hρ s t ω x) = S.H s t (ballRetract z ρ x) := funext fun ω => S.bandC_apply hst ω _
  rw [he]
  exact measurable_H_loc S hR hks hst (ballRetract_mem z hρ x) hq

variable {S : Setup K P} {ξ : ℝ}

/-- Locality of the distance of two mesh points in a cube which contains their balls. -/
theorem measurable_edge (hd : 3 ≤ d) (hξ : 0 < ξ) (X : MeshPoints S ξ) {R : ℝ} (hR : IsKernelRadius K R) {t : ℝ≥0} {k k' : ℕ} (hkk : k ≤ k')
    (hkt : (k' : ℝ≥0) ≤ t) (n n' : Zd d) {r q : ℝ} (hr : 0 < r) (h₁ : meshBall k n ⊆ cbox (vtx k n) r) (h₂ : meshBall k' n' ⊆ cbox (vtx k n) r)
    (hq : Real.sqrt d * r + R * (2 : ℝ) ^ (-(k : ℝ)) ≤ q) :
    Measurable[noiseBlockSigma P S.W (noiseBox {vtx k n} q ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(k : ℝ)))) ⊔
        MeasurableSpace.comap (X.unif k n) inferInstance ⊔ MeasurableSpace.comap (X.unif k' n') inferInstance]
      fun ω => weightedDistanceIn ξ (fun x => S.H k t x ω) (cbox (vtx k n) r) (X.pt t k n ω) (X.pt t k' n' ω) := by
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast hkk
  have hkt' : (k' : ℝ) ≤ t := by exact_mod_cast hkt
  have hd0 : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < d))
  have hρ : 0 < Real.sqrt d * r := mul_pos hd0 hr
  set z := vtx k n
  set O := cbox z r with hO
  have hOb : O ⊆ Metric.closedBall z (Real.sqrt d * r) := fun w hw => by
    rw [mem_closedBall_iff_norm]; exact norm_le_of_mem_cbox_S04Aco hw
  have hOc : IsCompact O := HigherDimLQGMetric.DGZ.isCompact_cbox z r
  have hOi : (interior O).Nonempty := ⟨z, interior_maximal (fun y hy i => (hy i).le) (HigherDimLFPP.DGZ.isOpen_obox z r) fun i => by simpa using hr⟩
  have hf := measurable_retField S hR le_rfl (hkk'.trans hkt') z hρ hq
  have hf' := measurable_retField S hR hkk' hkt' z hρ hq
  have hM := @measurable_sampled_dist d hd ξ hξ O hOc (PositiveQMetric.convex_cbox' z r) hOi Ω
    (noiseBlockSigma P S.W (noiseBox {z} q ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(k : ℝ)))) ⊔
      MeasurableSpace.comap (X.unif k n) inferInstance ⊔ MeasurableSpace.comap (X.unif k' n') inferInstance)
    (X.sampler k n) (X.sampler k' n') (X.measurable_sampler k n) (X.measurable_sampler k' n')
    (fun f u => h₁ (X.sampler_mem k n f u)) (fun f u => h₂ (X.sampler_mem k' n' f u)) (retField S z hρ k t) (retField S z hρ k' t)
    (X.unif k n) (X.unif k' n') (hf.mono (le_sup_left.trans le_sup_left) le_rfl) (hf'.mono (le_sup_left.trans le_sup_left) le_rfl)
    ((comap_measurable (X.unif k n)).mono (le_sup_right.trans le_sup_left) le_rfl) ((comap_measurable (X.unif k' n')).mono le_sup_right le_rfl)
  convert hM using 2 with ω
  rw [MeshPoints.pt, MeshPoints.pt, X.sampler_congr k n _ _ ((retField_eq S z hρ k t ω).mono (h₁.trans hOb)),
    X.sampler_congr k' n' _ _ ((retField_eq S z hρ k' t ω).mono (h₂.trans hOb))]
  exact dist_congr (fun x hx => (S.bandC_apply (hkk'.trans hkt') ω x).symm.trans (retField_eq S z hρ k t ω (hOb hx))) _ _

end NonposCharge.Proofs.S04Edg
