import NonposCharge.Proofs.S11CntE
import NonposCharge.Proofs.S11Con

/-!
# Proposition 11.17 (`prop:count`), part B2: failing contracts and changes of the weight

`NC M a D E`: there is `g ∈ 𝔹_a` such that `(D^g,E^g)` is not `M`-contracted. `nc_anti`: this is decreasing in `M`. `nc_tilt`: a weight `e^{ξg}` with `‖g‖_* ≤ a` changes `a'` to `a + a'`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Den NonposCharge.Proofs.Con

variable {d : ℕ}

theorem cubeProj_id {r : ℝ} {x : Space d} (hx : x ∈ cbox (0 : Space d) r) : cubeProj r x = x := by
  ext i
  have h := abs_le.1 (hx i)
  rw [PiLp.zero_apply, sub_zero] at h
  change max (-r) (min r (x i)) = x i
  rw [min_eq_right h.2, max_eq_right h.1]

theorem annA_sub17 : (annA : Set (Space d)) ⊆ cbox 0 17 := fun _ hx i => (hx.1 i).trans (by norm_num)

theorem norm_le_sup {x : Space d} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |x i| ≤ r) : ‖x‖ ≤ d * r := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ => by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
  calc _ ≤ (d : ℝ) * r ^ 2 := h1
    _ ≤ (d : ℝ) ^ 2 * r ^ 2 := by gcongr
    _ = _ := by ring

/-- A `C¹` function with `‖g‖_* ≤ a`, extended from `C_17`, is in `𝔹_a`. -/
theorem coarse_of_star {a : ℝ} (ha : 0 ≤ a) {g : Space d → ℝ} (hg : ContDiff ℝ 1 g) (h : starNorm g ≤ ENNReal.ofReal a) : IsCoarseFn a (g ∘ cubeProj 17) := by
  have h1 : ∀ x ∈ cbox (0 : Space d) 17, |g x| ≤ a ∧ ‖fderiv ℝ g x‖ ≤ a := fun x hx => by
    have h2 : max (ENNReal.ofReal |g x|) (ENNReal.ofReal ‖fderiv ℝ g x‖) ≤ ENNReal.ofReal a :=
      (le_iSup₂ (f := fun (x : Space d) (_ : x ∈ cbox (0 : Space d) 17) => max (ENNReal.ofReal |g x|) (ENNReal.ofReal ‖fderiv ℝ g x‖)) x hx).trans h
    exact ⟨(ENNReal.ofReal_le_ofReal_iff ha).1 ((le_max_left _ _).trans h2), (ENNReal.ofReal_le_ofReal_iff ha).1 ((le_max_right _ _).trans h2)⟩
  refine ⟨fun x hx => by simpa only [Function.comp, cubeProj_id hx] using (h1 x hx).1, fun x hx y hy r hr => ?_, fun x => ?_⟩
  · simp only [Function.comp, cubeProj_id hx, cubeProj_id hy]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Subsingleton.elim x y]; simp
    have hr0 : 0 ≤ r := (abs_nonneg _).trans (hr ⟨0, hd⟩)
    have h2 := (convex_cbox (0 : Space d) 17).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => (hg.differentiable one_ne_zero) z) (fun z hz => (h1 z hz).2) hx hy
    rw [Real.norm_eq_abs, abs_sub_comm] at h2
    have h3 : ‖y - x‖ ≤ d * r := norm_le_sup hr0 fun i => by simpa using hr i
    calc _ ≤ a * ‖y - x‖ := h2
      _ ≤ a * (d * r) := mul_le_mul_of_nonneg_left h3 ha
      _ = _ := by ring
  · change g (cubeProj 17 x) = g (cubeProj 17 (cubeProj 17 x))
    rw [cubeProj_id (cubeProj_mem (r := 17) (by norm_num) x)]

theorem coarse_add {a a' : ℝ} {g g' : Space d → ℝ} (h : IsCoarseFn a g) (h' : IsCoarseFn a' g') : IsCoarseFn (a + a') fun x => g x + g' x := by
  refine ⟨fun x hx => (abs_add_le _ _).trans (add_le_add (h.1 x hx) (h'.1 x hx)), fun x hx y hy r hr => ?_, fun x => ?_⟩
  · have e : g x + g' x - (g y + g' y) = (g x - g y) + (g' x - g' y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (h.2.1 x hx y hy r hr) (h'.2.1 x hx y hy r hr)).trans (le_of_eq (by ring)))
  · change g x + g' x = _; rw [h.2.2 x, h'.2.2 x]

/-! ### The weight outside of `𝐀` does not matter -/

theorem intDist_congr_tilt {ξ : ℝ} (hξ : 0 ≤ ξ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {F : Set (Space d)} {h₁ h₂ : C(Space d, ℝ)} (h : ∀ x ∈ F, h₁ x = h₂ x) (x y : Space d) :
    intDist (tiltMet ξ h₁ D) F x y = intDist (tiltMet ξ h₂ D) F x y := by
  have key : ∀ g q : C(Space d, ℝ), (∀ x ∈ F, g x = q x) → intDist (tiltMet ξ q D) F x y ≤ intDist (tiltMet ξ g D) F x y := fun g q h => by
    have h1 := weyl_compare hD hξ g q (F := F) (m := 0) (fun x hx => by rw [h x hx, sub_self, abs_zero]) x y
    rw [mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1
    exact h1
  exact le_antisymm (key _ _ fun x hx => (h x hx).symm) (key _ _ h)

theorem annPair_congr {ξ : ℝ} (hξ : 0 ≤ ξ) {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) {h₁ h₂ : C(Space d, ℝ)} (h : ∀ x ∈ (annA : Set (Space d)), h₁ x = h₂ x) :
    annPair (tiltMet ξ h₁ D) (tiltMet ξ h₁ E) = annPair (tiltMet ξ h₂ D) (tiltMet ξ h₂ E) := by
  have key : ∀ X : ExtMetric (Space d), IsLocallyRegular X → ∀ F : AIdx d, (tiltMet ξ h₁ X).fam F.1 = (tiltMet ξ h₂ X).fam F.1 := fun X hX F =>
    congrArg (epiOn F.1.1) (funext fun p => intDist_congr_tilt hξ hX (fun x hx => h x (F.2 hx)) p.1 p.2)
  exact funext fun F => Prod.ext (key D hD F) (key E hE F)

/-! ### Failing contracts -/

variable {K : NoiseKernel d} {ξ : ℝ} {v : ℕ → TestNoise d} {AP ℓ₀ ε₀ : ℝ}

/-- There is `g ∈ 𝔹_a` such that `(D^g,E^g)` is not `M`-contracted. -/
def NC (K : NoiseKernel d) (ξ : ℝ) (v : ℕ → TestNoise d) (AP ℓ₀ ε₀ : ℝ) (M : ℕ) (a : ℝ) (D E : ExtMetric (Space d)) : Prop :=
  ∃ g, IsCoarseFn a g ∧ ¬ IsContracted K ξ v AP ℓ₀ ε₀ M (tiltMet ξ g D) (tiltMet ξ g E)

theorem contracted_mono {M M' : ℕ} (hM : 1 ≤ M) (h : M ≤ M') {D E : ExtMetric (Space d)} (hC : IsContracted K ξ v AP ℓ₀ ε₀ M D E) : IsContracted K ξ v AP ℓ₀ ε₀ M' D E := by
  intro T P hP
  obtain ⟨i, hi, hB, hg⟩ := hC T P hP
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM' : (M : ℝ) ≤ M' := by exact_mod_cast h
  have h1 : 1 / (M' : ℝ) ≤ 1 / M := one_div_le_one_div_of_le (by linarith) hM'
  have h2 : 0 < 1 / (M' : ℝ) := one_div_pos.2 (by linarith)
  have h3 : 1 / (M : ℝ) < 1 := by linarith [hB.c_mem.1]
  refine ⟨i, hi.trans h, ⟨⟨by linarith, by linarith⟩, h2, hB.eps_pos, hB.bump, fun P T hP tm tp hm hp => ?_⟩, hg⟩
  rcases hB.alt P T hP tm tp hm hp with ⟨s₁, s₂, e1, e2, e3, e4, e5, e6, e7⟩ | h4
  · refine Or.inl ⟨s₁, s₂, e1, e2, e3, e4, e5, e6.trans (ENNReal.ofReal_le_ofReal ?_), (ENNReal.ofReal_le_ofReal h1).trans e7⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · exact Or.inr h4

theorem nc_anti {M M' : ℕ} (hM : 1 ≤ M) (h : M ≤ M') {a : ℝ} {D E : ExtMetric (Space d)} (hC : NC K ξ v AP ℓ₀ ε₀ M' a D E) : NC K ξ v AP ℓ₀ ε₀ M a D E := by
  obtain ⟨g, h1, h2⟩ := hC
  exact ⟨g, h1, fun h3 => h2 (contracted_mono hM h h3)⟩

theorem nc_zero {M : ℕ} {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) : NC K ξ v AP ℓ₀ ε₀ M 0 D E ↔ ¬ IsContracted K ξ v AP ℓ₀ ε₀ M D E := by
  constructor
  · rintro ⟨g, h1, h2⟩
    have h3 : g = fun _ => 0 := funext fun x => abs_nonpos_iff.1 (coarse_bdd h1 x)
    rwa [h3, tilt_zero ξ hD, tilt_zero ξ hE] at h2
  · intro h
    refine ⟨fun _ => 0, ⟨fun x _ => by simp, fun x _ y _ r _ => by simp, fun _ => rfl⟩, ?_⟩
    rwa [tilt_zero ξ hD, tilt_zero ξ hE]

/-- Contracts depend on the internal metrics in `𝐀` only. -/
theorem contracted_congr (hd : 2 ≤ d) (hξ : 0 ≤ ξ) (hv : ∀ i, NonposCharge.IsBump ((v i).T K)) (hε : 0 < ε₀) {M : ℕ} (hM : 2 ≤ M) {D E D' E' : ExtMetric (Space d)}
    (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) (hD' : IsLocallyRegular D') (hE' : IsLocallyRegular E') (h : annPair D E = annPair D' E') :
    IsContracted K ξ v AP ℓ₀ ε₀ M D E ↔ IsContracted K ξ v AP ℓ₀ ε₀ M D' E' := by
  obtain ⟨S, -, hS⟩ := exists_ncSet (AP := AP) (ℓ₀ := ℓ₀) hd hξ hv hε hM (a := 0) le_rfl
  have h1 := (hS D E hD hE).trans (nc_zero hD hE)
  have h2 := (hS D' E' hD' hE').trans (nc_zero hD' hE')
  rw [h] at h1
  exact not_iff_not.1 (h1.symm.trans h2)

theorem nc_tilt (hd : 2 ≤ d) (hξ : 0 ≤ ξ) (hv : ∀ i, NonposCharge.IsBump ((v i).T K)) (hε : 0 < ε₀) {M : ℕ} (hM : 2 ≤ M) {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') {D E : ExtMetric (Space d)}
    (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) {g : Space d → ℝ} (hg : ContDiff ℝ 1 g) (hga : starNorm g ≤ ENNReal.ofReal a)
    (h : NC K ξ v AP ℓ₀ ε₀ M a' (tiltMet ξ g D) (tiltMet ξ g E)) : NC K ξ v AP ℓ₀ ε₀ M (a + a') D E := by
  obtain ⟨g', h1, h2⟩ := h
  have hg' := coarse_continuous ha' h1
  have h3 := coarse_of_star ha hg hga
  have hp := coarse_continuous ha h3
  refine ⟨_, coarse_add h3 h1, fun h4 => h2 ?_⟩
  rw [tilt_tilt hg.continuous hg' hD, tilt_tilt hg.continuous hg' hE]
  refine (contracted_congr hd hξ hv hε hM (tilt_regular hD (hg.continuous.add hg')) (tilt_regular hE (hg.continuous.add hg')) (tilt_regular hD (hp.add hg')) (tilt_regular hE (hp.add hg')) ?_).2 h4
  exact annPair_congr hξ hD hE (h₁ := ⟨fun x => g x + g' x, hg.continuous.add hg'⟩) (h₂ := ⟨fun x => (g ∘ cubeProj 17) x + g' x, hp.add hg'⟩) fun x hx => by
    change g x + g' x = g (cubeProj 17 x) + g' x
    rw [cubeProj_id (annA_sub17 hx)]

end NonposCharge.Proofs.Cnt
