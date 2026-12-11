import ConformalDimension.Rooting.LocalComparison
import ConformalDimension.Hull.MetricMeasurabilityBasic
import HigherDimLQGMetric.Sharp.ScaledMetric

/-!
# Translation covariance of hull data and of `v_j^{(b)}` (blueprint C §C.7.3.4 (iii), first equality; packet PC5)

For the translate `τ_a D = D(· + a, · + a)` (`transl a D`, HigherDimLQGMetric's `ContMetric.affine 1 _ a`, the form
in which the coordinate-change axiom (IV) of a strong metric is stated at `r = 1`):

* `e^{τ_a D}_y(p) = e^D_{y+a}(p + a)` (`escLevel_transl`; escape paths are translated);
* hulls and hull spheres are translated (`hullOpen_transl`, `hullClosed_transl`, `hullSphere_transl`), inner and
  outer radii and `D`-diameters are invariant (`inRad_preimage_add`, `outRad_preimage_add`, `dDiam_transl`);
* hence `F_*^{(b)}(τ_a D; y, j) ⟺ F_*^{(b)}(D; y + a, j)` and
  `v_j^{(b)}(τ_a D, y; R₀) = v_j^{(b)}(D, y + a; R₀)` (`fStarB_transl`, `vWeight_transl`); in particular
  `v_j(D, x) = v_j^{(1)}(τ_x D, 0; 1)`, the first equality of §C.7.3.4 (iii);
* `τ_a` preserves the standing hypotheses (`isLength_transl`, `properSpace_transl`);
* the bin comparison read at the root: `vWeight_le_vWeight_bin_transl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

namespace ConformalDimension.Rooting

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull ConformalDimension.Graph

variable {d : ℕ}

/-- The translate `τ_a D = D(· + a, · + a)` (HigherDimLQGMetric's `ContMetric.affine 1 _ a`). -/
abbrev transl (a : Rd d) (D : ContMetric d) : ContMetric d := D.affine 1 one_ne_zero a

theorem transl_apply (a : Rd d) (D : ContMetric d) (u v : Rd d) :
    (transl a D).1 (u, v) = D.1 (u + a, v + a) := by
  simp only [transl, ContMetric.affine_apply, one_smul]

theorem isLength_transl (a : Rd d) {D : ContMetric d} (hD : D.IsLength) : (transl a D).IsLength :=
  ContMetric.isLength_affine one_ne_zero a hD

theorem properSpace_transl (a : Rd d) (D : ContMetric d) [ProperSpace D.Space] :
    ProperSpace (transl a D).Space := by
  refine properSpace_of_coercive _ fun M => ?_
  obtain ⟨R, hR⟩ := exists_lt_metric_of_norm_ge D a M
  refine ⟨R, fun z hz => ?_⟩
  rw [transl_apply, zero_add]
  exact hR (z + a) (by rwa [add_sub_cancel_right])

/-! ### Escape levels -/

/-- The translated path `t ↦ γ t + a`. -/
def shiftPath (a : Rd d) (γ : C(ℝ, Rd d)) : C(ℝ, Rd d) := ⟨fun t => γ t + a, by fun_prop⟩

@[simp] theorem shiftPath_apply (a : Rd d) (γ : C(ℝ, Rd d)) (t : ℝ) : shiftPath a γ t = γ t + a := rfl

theorem shiftPath_shiftPath_neg (a : Rd d) (γ : C(ℝ, Rd d)) : shiftPath a (shiftPath (-a) γ) = γ := by
  ext t; simp

theorem shiftPath_mem_escPaths (a : Rd d) {p : Rd d} {γ : C(ℝ, Rd d)}
    (hγ : γ ∈ escPaths (cocompact (Rd d)) p) : shiftPath a γ ∈ escPaths (cocompact (Rd d)) (p + a) := by
  refine ⟨by simp [hγ.1], ?_⟩
  have h := (tendsto_cocompact_iff_norm (0 : Rd d)).1 hγ.2
  refine (tendsto_cocompact_iff_norm (a : Rd d)).2 ?_
  simpa using h

theorem lev_transl (a : Rd d) (D : ContMetric d) (y : Rd d) (γ : C(ℝ, Rd d)) :
    lev (transl a D) y γ = lev D (y + a) (shiftPath a γ) := by
  simp only [lev, transl_apply, shiftPath_apply]

/-- **Escape levels of the translate**: `e^{τ_a D}_y(p) = e^D_{y+a}(p + a)`. -/
theorem escLevel_transl (a : Rd d) (D : ContMetric d) (y p : Rd d) :
    escLevel (transl a D) (cocompact (Rd d)) y p = escLevel D (cocompact (Rd d)) (y + a) (p + a) := by
  unfold escLevel
  congr 1
  ext l
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨shiftPath a γ, shiftPath_mem_escPaths a hγ, (lev_transl a D y γ).symm⟩
  · rintro ⟨γ', hγ', rfl⟩
    have hmem : shiftPath (-a) γ' ∈ escPaths (cocompact (Rd d)) p := by
      have := shiftPath_mem_escPaths (-a) hγ'
      rwa [add_neg_cancel_right] at this
    exact ⟨shiftPath (-a) γ', hmem, by rw [lev_transl, shiftPath_shiftPath_neg]⟩

/-! ### Hulls, radii, diameters -/

theorem hullOpen_transl (a : Rd d) (D : ContMetric d) (y : Rd d) (ρ : ℝ) :
    hullOpen (transl a D) y ρ = (fun z => z + a) ⁻¹' hullOpen D (y + a) ρ := by
  ext z; simp only [mem_preimage, mem_hullOpen, escLevel_transl]

theorem hullClosed_transl (a : Rd d) (D : ContMetric d) (y : Rd d) (ρ : ℝ) :
    hullClosed (transl a D) y ρ = (fun z => z + a) ⁻¹' hullClosed D (y + a) ρ := by
  ext z; simp only [mem_preimage, mem_hullClosed, escLevel_transl]

theorem hullSphere_transl (a : Rd d) (D : ContMetric d) (y : Rd d) (v : ℝ) :
    hullSphere (transl a D) y v = (fun z => z + a) ⁻¹' hullSphere D (y + a) v := by
  ext z; simp only [mem_preimage, mem_hullSphere, escLevel_transl, transl_apply]

theorem inRad_preimage_add (a y : Rd d) (H : Set (Rd d)) :
    inRad y ((fun z => z + a) ⁻¹' H) = inRad (y + a) H := by
  unfold inRad
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h w hw
    have hw' : w - a ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢; rwa [sub_sub, add_comm a y]
    have := h hw'
    simpa using this
  · intro h z hz
    have hz' : z + a ∈ Metric.ball (y + a) r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢; rwa [add_sub_add_right_eq_sub]
    exact h hz'

theorem outRad_preimage_add (a y : Rd d) (H : Set (Rd d)) :
    outRad y ((fun z => z + a) ⁻¹' H) = outRad (y + a) H := by
  unfold outRad
  congr 1
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z + a, hz, by simp only [add_sub_add_right_eq_sub]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w - a, by simpa using hw, by simp only [sub_sub, add_comm a y]⟩

theorem dDiam_transl (a : Rd d) (D : ContMetric d) (S : Set (Rd d)) :
    dDiam (transl a D) ((fun z => z + a) ⁻¹' S) = dDiam D S := by
  let f : (transl a D).Space → D.Space := fun z => D.pt ((transl a D).unpt z + a)
  have hf : Isometry f := Isometry.of_dist_eq fun u w => by
    show D.1 ((transl a D).unpt u + a, (transl a D).unpt w + a) =
      (transl a D).1 ((transl a D).unpt u, (transl a D).unpt w)
    rw [transl_apply]
  have himg : f '' ((transl a D).pt '' ((fun z => z + a) ⁻¹' S)) = D.pt '' S := by
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z + a, hz, rfl⟩
    · rintro ⟨w', hw', rfl⟩
      refine ⟨(transl a D).pt (w' - a), ⟨w' - a, by simpa using hw', rfl⟩, ?_⟩
      show D.pt (w' - a + a) = D.pt w'
      rw [sub_add_cancel]
  unfold dDiam
  rw [← himg, hf.diam_image]

theorem bigSphereRadii_transl (a : Rd d) (D : ContMetric d) (y : Rd d) (c : ℝ) :
    bigSphereRadii (transl a D) y c = bigSphereRadii D (y + a) c := by
  ext v
  simp only [bigSphereRadii, mem_ofPred_eq, hullSphere_transl, dDiam_transl]

/-! ### `F_*^{(b)}` and `v_j^{(b)}` -/

theorem fStarB_transl (a : Rd d) (D : ContMetric d) (α ζ R₀ b : ℝ) (j : ℤ) (y : Rd d) :
    FStarB (transl a D) α ζ R₀ b j y ↔ FStarB D α ζ R₀ b j (y + a) := by
  unfold FStarB
  rw [bigSphereRadii_transl]

/-- **Translation covariance of the weights**: `v_j^{(b)}(τ_a D, y; R₀) = v_j^{(b)}(D, y + a; R₀)`. -/
theorem vWeight_transl (a : Rd d) (D : ContMetric d) (α ζ η R₀ b : ℝ) (j : ℤ) (y : Rd d) :
    vWeight (transl a D) α ζ η R₀ b j y = vWeight D α ζ η R₀ b j (y + a) := by
  unfold vWeight
  rw [hullClosed_transl, hullOpen_transl, outRad_preimage_add, inRad_preimage_add,
    propext (fStarB_transl a D α ζ R₀ b j y)]

/-- `v_j(D, x) = v_j^{(1)}(τ_x D, 0; 1)` (blueprint C §C.7.3.4 (iii), first equality), for every `b`, `R₀`. -/
theorem vWeight_transl_zero (x : Rd d) (D : ContMetric d) (α ζ η R₀ b : ℝ) (j : ℤ) :
    vWeight (transl x D) α ζ η R₀ b j 0 = vWeight D α ζ η R₀ b j x := by
  rw [vWeight_transl, zero_add]

/-- **The bin comparison at the root** (blueprint C §C.7.3.4 (iii)): if the translate `D₀ = τ_x D` and `D₁` satisfy
the local comparison at `0` with factor `Λ ∈ [λ, bλ]` and escape bound `m`, and `64 α^{j−1} < m/3`, then
`v_j(D, x) ≤ v_j^{(b)}(D₁, 0; λ)`. -/
theorem vWeight_le_vWeight_bin_transl (hd : 0 < d) {D D₁ : ContMetric d} {x : Rd d} {U : Set (Rd d)}
    {ρ Λ m : ℝ} (hC : LocalComparison (transl x D) D₁ U 0 ρ Λ m) [ProperSpace D.Space] [ProperSpace D₁.Space]
    {α ζ η b lam : ℝ} {j : ℤ} (hα : 0 < α) (hα1 : α ≤ 1) (hζ : 0 ≤ ζ) (hlam : 0 < lam) (hlo : lam ≤ Λ)
    (hhi : Λ ≤ b * lam) (hj : 64 * rScale α 1 (j - 1) < m / 3) :
    vWeight D α ζ η 1 1 j x ≤ vWeight D₁ α ζ η lam b j 0 := by
  have : ProperSpace (transl x D).Space := properSpace_transl x D
  rw [← vWeight_transl_zero x D]
  exact hC.vWeight_le_vWeight_bin hd hα hα1 hζ hlam hlo hhi hj

end ConformalDimension.Rooting
