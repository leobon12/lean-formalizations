import GMCTilings.Rerooting.Reroot
import HigherDimLQGMetric.Field.SphereAvgBasic
import LBMHigherDim.Prototype.ConeLBM

/-!
# The section step of Theorem E (blueprint L6, Lemma L6.17 and the end of the proof of Theorem E)

On the state space `E = 𝒟'(ℝ^d) × C(ℝ, ℝ^d)` with GMCTilings' dilation flow `a_τ = flowX Q τ` and rerooting `ρ_t = rerootX t`
(`GMCTilings/Rerooting/Reroot.lean`; blueprint L6, Definition L6.1 (e), Lemma L6.2 (a)):

* `rerootE Q t x = (f(X_t + R·) + Q log R, R⁻¹(X_{t+·} − X_t))` with `R = embedRadius Q f X_t` — the left side of Theorem E;
* `map_rerootE_eq` (**the section step**): if the suspension `κ ∫ (a_τ)_# C dτ` of a probability measure `C` is invariant
  under `ρ_t` (Corollary L6.15 with Proposition L6.11), `C` sits at height `0` for a measurable height `Tm₀` (Lemma L6.12), and
  `C`-a.e. `ξ` lies in a measurable set `G` on whose points the dilated fields `a_τ ξ` have last-passage radius exactly `e^τ`
  at `0` for EVERY `τ` (Lemma L6.4 (f) with Lemma L6.12), then `C`-a.s. the level set at `X_t` is nonempty, bounded, with a
  positive supremum, and `rerootE Q t` preserves `C`.

The proof is GMCTilings' `map_secHat_eq` (Lemma L6.17 with the orbit-averaged height, blueprint Remark L6.21), followed by
the identification `rerootE Q t = secHat ∘ ρ_t` `C`-a.s.: the section point `z = secHat(ρ_t x)` has law `C`, so `z ∈ G`
a.s., and `ρ_t x = a_c z` with `c` the averaged height, so the radius at `X_t` is `e^c`. Here `G` need not be invariant.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings.Rerooting
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The left side of Theorem E: `(f(X_t + R·) + Q log R, R⁻¹(X_{t+·} − X_t))` with `R = sup{r > 0 : f_r(X_t) + Q log r = 0}`. -/
noncomputable def rerootE (Q t : ℝ) (x : DistRd d × PathR d) : DistRd d × PathR d :=
  (GMCTilings.coneMove Q (x.2 t) (embedRadius Q x.1 (x.2 t)) 0 x.1,
    recenterScale t (embedRadius Q x.1 (x.2 t)) x.2)

/-- The last-passage radius of `f` at `0` is `R`, the level set being nonempty and bounded above. -/
def IsLevelAt (Q : ℝ) (f : DistRd d) (R : ℝ) : Prop :=
  (embedLevelSet Q f 0).Nonempty ∧ BddAbove (embedLevelSet Q f 0) ∧ embedRadius Q f 0 = R

/-- Exact translation covariance of the level set (HigherDimLQGMetric's `sphereAvg_affineComp_one`). -/
theorem embedLevelSet_affineComp_one (Q : ℝ) (z : Rd d) (f : DistRd d) :
    embedLevelSet Q (affineComp 1 z f) 0 = embedLevelSet Q f z := by
  ext r
  simp only [embedLevelSet, Set.mem_ofPred_eq, sphereAvg_affineComp_one, zero_add]

theorem embedRadius_affineComp_one (Q : ℝ) (z : Rd d) (f : DistRd d) :
    embedRadius Q (affineComp 1 z f) 0 = embedRadius Q f z := by
  simp only [embedRadius, embedLevelSet_affineComp_one]

theorem recenterScale_eq_smul_shiftR (t R : ℝ) (X : PathR d) : recenterScale t R X = R⁻¹ • shiftR t X := by
  ext1 s
  rfl

/-- The section after the rerooting, for any height (GMCTilings' `secX_rerootX`, for a general `Tm₀`). -/
theorem secHat_rerootX (Q : ℝ) (Tm₀ : DistRd d × PathR d → ℝ) (t : ℝ) (x : DistRd d × PathR d) :
    secHat (flowX Q) Tm₀ (rerootX t x) =
      (GMCTilings.coneMove Q (x.2 t) (Real.exp (tmHat (flowX Q) Tm₀ (rerootX t x))) 0 x.1,
        (Real.exp (tmHat (flowX Q) Tm₀ (rerootX t x)))⁻¹ • shiftR t x.2) := by
  set c := tmHat (flowX Q) Tm₀ (rerootX t x) with hc
  refine Prod.ext ?_ ?_
  · show GMCTilings.coneMove Q 0 (Real.exp (- -c)) 0 (affineComp 1 (x.2 t) x.1) = _
    rw [neg_neg]
    simp only [GMCTilings.coneMove]
    rw [affineComp_affineComp]
    simp
  · show (Real.exp (- -c))⁻¹ • shiftR t x.2 = _
    rw [neg_neg]

/-- **The section step of Theorem E** (blueprint L6, Lemma L6.17 and the proof of Theorem E). -/
theorem map_rerootE_eq {Q κ : ℝ} (hκ : 0 < κ) {C : Measure (DistRd d × PathR d)} [IsProbabilityMeasure C]
    {Tm₀ : DistRd d × PathR d → ℝ} (hTm : Measurable Tm₀) (hC : ∀ᵐ ξ ∂C, ∀ᵐ τ : ℝ, Tm₀ (flowX Q τ ξ) = τ)
    {G : Set (DistRd d × PathR d)} (hGm : MeasurableSet G) (hGC : ∀ᵐ ξ ∂C, ξ ∈ G)
    (hG : ∀ z ∈ G, ∀ τ : ℝ, IsLevelAt Q (flowX Q τ z).1 (Real.exp τ)) (t : ℝ)
    (hTM : (suspension (ENNReal.ofReal κ) C (flowX Q)).map (rerootX t) = suspension (ENNReal.ofReal κ) C (flowX Q)) :
    (∀ᵐ x ∂C, (embedLevelSet Q x.1 (x.2 t)).Nonempty ∧ BddAbove (embedLevelSet Q x.1 (x.2 t)) ∧
        0 < embedRadius Q x.1 (x.2 t)) ∧
      AEMeasurable (rerootE Q t) C ∧ C.map (rerootE Q t) = C := by
  have ha := measurable_flowX_uncurry (d := d) Q
  have hsec := map_secHat_eq ha hTm (measurable_rerootX t) (by simpa using hκ) ENNReal.ofReal_ne_top
    (flowX_flowX Q) (flowX_zero Q) hC hTM (fun x τ => rerootX_flowX Q t τ x)
  set S : DistRd d × PathR d → DistRd d × PathR d := secHat (flowX Q) Tm₀ ∘ rerootX t with hSdef
  have hSm : Measurable S := by
    have h1 : Measurable fun x : DistRd d × PathR d => (-tmHat (flowX Q) Tm₀ x, x) :=
      (measurable_tmHat ha hTm).neg.prodMk measurable_id
    exact (ha.comp h1).comp (measurable_rerootX t)
  -- the section point lies in `G`, a.s.
  have hSG : ∀ᵐ x ∂C, S x ∈ G := by
    have h1 : ∀ᵐ y ∂(C.map S), y ∈ G := by rw [hsec]; exact hGC
    exact (ae_map_iff hSm.aemeasurable hGm).1 h1
  -- on that event, the explicit radius is `e^c` and `rerootE = S`
  have hkey : ∀ x, S x ∈ G → IsLevelAt Q (rerootX t x).1 (Real.exp (tmHat (flowX Q) Tm₀ (rerootX t x))) := by
    intro x hx
    set c := tmHat (flowX Q) Tm₀ (rerootX t x) with hc
    have h1 := hG _ hx c
    have h2 : flowX Q c (S x) = rerootX t x := by
      show flowX Q c (flowX Q (-c) (rerootX t x)) = rerootX t x
      rw [flowX_flowX, add_neg_cancel, flowX_zero]
    rwa [h2] at h1
  have hae : rerootE Q t =ᵐ[C] S := by
    filter_upwards [hSG] with x hx
    obtain ⟨-, -, h3⟩ := hkey x hx
    have e : (rerootX t x).1 = affineComp 1 (x.2 t) x.1 := rfl
    rw [e, embedRadius_affineComp_one] at h3
    show rerootE Q t x = secHat (flowX Q) Tm₀ (rerootX t x)
    rw [secHat_rerootX, rerootE, h3, recenterScale_eq_smul_shiftR]
  refine ⟨?_, ⟨S, hSm, hae⟩, ?_⟩
  · filter_upwards [hSG] with x hx
    obtain ⟨h1, h2, h3⟩ := hkey x hx
    have e : (rerootX t x).1 = affineComp 1 (x.2 t) x.1 := rfl
    rw [e, embedLevelSet_affineComp_one] at h1 h2
    rw [e, embedRadius_affineComp_one] at h3
    exact ⟨h1, h2, h3 ▸ Real.exp_pos _⟩
  · rw [Measure.map_congr hae, hsec]

end LBMHigherDim
