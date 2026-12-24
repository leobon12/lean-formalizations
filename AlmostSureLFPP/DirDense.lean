import AlmostSureLFPP.DirNoise
import AlmostSureLFPP.SkelVocC
import NonposCharge.Proofs.S11Prof
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# J20, sixth part: countable dense families of directions

`C_c^∞(ℝ^d)` is dense in `C(ℝ^d)` for locally uniform convergence, and so is `{Tv}`, `v` a test function of the noise which lives on scales `u < 1`; `Tv` has compact support. A dense subset of `C(ℝ^d)` contains a dense sequence.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Dir

variable {d : ℕ}

/-- density for uniform convergence on cubes -/
def Dns (G : Set C(Space d, ℝ)) : Prop := ∀ (g : C(Space d, ℝ)) (R η : ℝ), 0 < η → ∃ f ∈ G, ∀ x ∈ cbox 0 R, |f x - g x| ≤ η

/-- a dense set contains a dense sequence -/
theorem Dns.exists_seq {G : Set C(Space d, ℝ)} (hG : Dns G) : ∃ f : ℕ → C(Space d, ℝ), (∀ i, f i ∈ G) ∧ Skel.IsDir f := by
  obtain ⟨t, hts, htc, hst⟩ := (IsSeparable.of_separableSpace G).exists_countable_dense_subset
  have key : ∀ (g : C(Space d, ℝ)) (R η : ℝ), 0 < η → ∃ f ∈ t, ∀ x ∈ cbox 0 R, |f x - g x| ≤ η := fun g R η hη => by
    obtain ⟨f₀, hf₀, h1⟩ := hG g R (η / 2) (by positivity)
    have h2 := Metric.tendstoUniformlyOn_iff.1 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (tendsto_id (x := 𝓝 f₀)) (cbox 0 R) (HigherDimLQGMetric.DGZ.isCompact_cbox _ _)) (η / 2) (by positivity)
    obtain ⟨f, hf, hft⟩ := mem_closure_iff_nhds.1 (hst hf₀) _ h2
    refine ⟨f, hft, fun x hx => ?_⟩
    have h3 : dist (f₀ x) (f x) < η / 2 := hf x hx
    rw [Real.dist_eq, abs_sub_comm] at h3
    have h4 := abs_sub_le (f x) (f₀ x) (g x)
    linarith [h1 x hx]
  have hne : t.Nonempty := let ⟨f, hf, _⟩ := key 0 0 1 one_pos; ⟨f, hf⟩
  obtain ⟨f, rfl⟩ := htc.exists_eq_range hne
  refine ⟨f, fun i => hts ⟨i, rfl⟩, fun g R η hη => ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := key g R η hη
  exact ⟨i, h⟩

/-- the smooth functions with compact support -/
def Csm (d : ℕ) : Set C(Space d, ℝ) := {f | ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f}

theorem dns_csm : Dns (Csm d) := fun g R η hη => by
  have hK := HigherDimLQGMetric.DGZ.isCompact_cbox (0 : Space d) R
  obtain ⟨χ, h1, -, h2, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty _)
  obtain ⟨f, hf, h3, h4⟩ := (χ.continuous.mul g.continuous).exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => η) continuous_const fun _ => hη
  refine ⟨⟨f, hf.continuous⟩, ⟨hf, ?_⟩, fun x hx => ?_⟩
  · exact (h2.mul_right (f' := g)).mono' (h4.trans (subset_tsupport _))
  · have h6 : χ x = 1 := h1 hx
    have h5 : |f x - χ x * g x| ≤ η := (h3 x).le
    rw [h6, one_mul] at h5
    exact h5

/-- the directions of the noise -/
def Tnm (K : NoiseKernel d) : Set C(Space d, ℝ) := {f | HasCompactSupport f ∧ ∃ v : TestNoise d, (∀ p : ℝ × Space d, 1 ≤ p.1 → v.toFun p = 0) ∧ ∀ x, f x = v.T K x}

theorem dns_tnm (K : NoiseKernel d) : Dns (Tnm K) := fun g R η hη => by
  obtain ⟨f, ⟨hf, hc⟩, h1⟩ := dns_csm g R (η / 2) (by positivity)
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous f.continuous) (η / 2) (by positivity)
  obtain ⟨v, hv, hvc, h3⟩ := Prof.exists_testNoise K hf (S := tsupport f) hc.isCompact (fun y hy => image_eq_zero_of_notMem_tsupport hy) hδ one_pos
  refine ⟨⟨v.T K, hvc⟩, ⟨?_, v, fun p hp => ?_, fun _ => rfl⟩, fun x hx => ?_⟩
  · refine HasCompactSupport.intro (hc.isCompact.cthickening (r := δ)) fun x hx => ?_
    have h4 := h3 x 0 0 fun y hy => by
      have : f y = 0 := image_eq_zero_of_notMem_tsupport fun hy' => hx (Metric.mem_cthickening_of_dist_le x y δ _ hy' (by rw [dist_comm]; exact hy.le))
      rw [this]; exact ⟨le_rfl, le_rfl⟩
    exact le_antisymm h4.2 h4.1
  · by_contra h
    exact absurd (hv (subset_tsupport _ h)).1.2 (not_lt.2 hp)
  · have h4 := h3 x (f x - η / 2) (f x + η / 2) fun y hy => by
      have h5 : dist (f y) (f x) < η / 2 := h2 hy
      rw [Real.dist_eq, abs_lt] at h5
      constructor <;> linarith [h5.1, h5.2]
    have h6 := abs_le.1 (h1 x hx)
    change |v.T K x - g x| ≤ η
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2, h6.1, h6.2]

end AlmostSureLFPP.Dir
