import PositiveQMetric.S09.BridgedConvKernel

/-!
# Realization and coarse × fine split for a general terminal kernel (bridged)

Rounds 4–5 built the coordinate realization and the split for the sharp terminal field `Xₙ = Hₙ`.
Here the terminal field is the white-noise integral of an arbitrary continuous kernel family
`qT n : C(Space d, WN d)` (for the convolution objective, `convKernelMap`). The barrier fields stay
the sharp fields. Everything is stated for the combined kernel family `allKernels Kn qT`
(`inl k ↦ g_k`, `inr n ↦ qT n`), under one hypothesis `TermCanonical qT`: the canonical coordinate
field of each `qT n` is a version of the canonical white noise along `qT n`.

* `coordRfT_realization`: on any white-noise space, versions of `W ∘ qT n` and the sharp fields are a.s.
  the coordinate fields `coordRfT (coordBasis d) Kn (qT n)` of the white-noise coordinates, which are
  shift covariant with terminal kernel `qT n`.
* `coordRfT_eq_basisChange`, `coordGoodT_full`: change of basis, goodness of a.e. coordinate.
* `splitRcT`, `coordRfT_eq_splitRcT`, `splitRcT_covariant`: the split realization, its factorization,
  and its coarse covariance with any coarse kernel `qc` having the same pairing as `qT n` with the
  coarse subspace.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped RealInnerProductSpace NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The barrier kernels (`inl k`) and the terminal kernels (`inr n`). -/
def allKernels (Kn : NoiseKernel d) (qT : ℕ → C(Space d, WhiteNoiseIndex d)) :
    ℕ ⊕ ℕ → C(Space d, WhiteNoiseIndex d) :=
  Sum.elim (sharpKernelMap Kn) qT

/-- The canonical coordinate fields of the terminal kernels are versions. -/
def TermCanonical (qT : ℕ → C(Space d, WhiteNoiseIndex d)) : Prop :=
  ∀ n z, (fun y => coordField (coordBasis d) (qT n) y z) =ᵐ[stdP] coordLim (coordBasis d) (qT n z)

theorem allKernels_canonical (Kn : NoiseKernel d) {qT : ℕ → C(Space d, WhiteNoiseIndex d)}
    (hq : TermCanonical qT) :
    ∀ c z, (fun y => coordField (coordBasis d) (allKernels Kn qT c) y z) =ᵐ[stdP]
      coordLim (coordBasis d) (allKernels Kn qT c z)
  | Sum.inl k, z => canonical_sharp_ae Kn k z
  | Sum.inr n, z => hq n z

/-- The realization with barrier fields `g_k` and terminal kernel `qT`. -/
def coordRfT (w : ℕ → WhiteNoiseIndex d) (Kn : NoiseKernel d) (qT : C(Space d, WhiteNoiseIndex d))
    (y : Coord) : (ℕ → C(Space d, ℝ)) × C(Space d, ℝ) :=
  ((fun k => coordField w (sharpKernelMap Kn k) y), coordField w qT y)

theorem measurable_coordRfT (w : ℕ → WhiteNoiseIndex d) (Kn : NoiseKernel d)
    (qT : C(Space d, WhiteNoiseIndex d)) : Measurable (coordRfT w Kn qT) :=
  (measurable_pi_iff.2 fun _ => measurable_coordField _ _).prodMk (measurable_coordField _ _)

/-- **The realization on the paper's probability space.** -/
theorem coordRfT_realization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (Kn : NoiseKernel d)
    (qT : C(Space d, WhiteNoiseIndex d)) (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W Kn (k : ℝ≥0) (fun x ω => H k ω x))
    (X : Ω → C(Space d, ℝ)) (hX : ∀ z, (fun ω => X ω z) =ᵐ[P] W (qT z)) :
    Measurable (coordRfT (coordBasis d) Kn qT) ∧
      S06CoordinateCovariant Kn qT (coordBasis d) (coordRfT (coordBasis d) Kn qT) ∧
      ∀ᵐ ω ∂P, ((fun k => H k ω), X ω) = coordRfT (coordBasis d) Kn qT
        (fun i => W (coordBasis d i) ω) := by
  have hH : ∀ k z, (fun ω => H k ω z) =ᵐ[P] W (sharpKernelMap Kn k z) := by
    intro k z
    rw [sharpKernelMap_apply, bandVector_eq_bandVec]
    exact (hsharp k).ae_eq z
  let G : Option ℕ → C(Space d, WhiteNoiseIndex d) := fun o => o.elim qT (sharpKernelMap Kn)
  let F : Option ℕ → Ω → C(Space d, ℝ) := fun o => o.elim X H
  have hF : ∀ c z, (fun ω => F c ω z) =ᵐ[P] W (G c z) := by
    rintro (_ | k) z
    · exact hX z
    · exact hH k z
  obtain ⟨-, hae, hcov⟩ := exists_coordinateRealization hW orthonormal_coordBasis
    hasCoordExpansion_coordBasis G F hF
  refine ⟨measurable_coordRfT _ Kn qT, fun j => ?_, ?_⟩
  · filter_upwards [hcov j] with y hy x
    refine Prod.ext ?_ ?_
    · funext k
      change coordField (coordBasis d) (G (some k)) (joinN j x y) = _
      rw [hy x (some k)]
      ext z
      rfl
    · change coordField (coordBasis d) (G none) (joinN j x y) = _
      rw [hy x none]
      ext z
      rfl
  · filter_upwards [hae] with ω hω
    exact Prod.ext (funext fun k => (hω (some k)).symm) (hω none).symm

/-- **Change of coordinates** for all kernels. -/
theorem coordRfT_eq_basisChange {w : ℕ → WhiteNoiseIndex d} (hw : Orthonormal ℝ w)
    (hws : HasCoordExpansion w) (Kn : NoiseKernel d) {qT : ℕ → C(Space d, WhiteNoiseIndex d)}
    (hq : TermCanonical qT) :
    ∀ᵐ y ∂stdP, ∀ n, coordRfT (coordBasis d) Kn (qT n) y =
      coordRfT w Kn (qT n) (basisChange w y) := by
  obtain ⟨-, hae, -⟩ := exists_coordinateRealization isWhiteNoise_canonical hw hws
    (allKernels Kn qT) (fun c y => coordField (coordBasis d) (allKernels Kn qT c) y)
    (allKernels_canonical Kn hq)
  filter_upwards [hae] with y hy n
  exact Prod.ext (funext fun k => (hy (Sum.inl k)).symm) (hy (Sum.inr n)).symm

/-- The coordinates good for every kernel have full measure. -/
theorem coordGoodT_full {w : ℕ → WhiteNoiseIndex d} (hw : Orthonormal ℝ w)
    (hws : HasCoordExpansion w) (Kn : NoiseKernel d) {qT : ℕ → C(Space d, WhiteNoiseIndex d)}
    (hq : TermCanonical qT) :
    MeasurableSet {y : Coord | ∀ c, CoordGood w (allKernels Kn qT c) y} ∧
      stdP {y : Coord | ∀ c, CoordGood w (allKernels Kn qT c) y}ᶜ = 0 :=
  stdP_compl_coordGood_eq_zero isWhiteNoise_canonical hw hws (allKernels Kn qT)
    (fun c y => coordField (coordBasis d) (allKernels Kn qT c) y) (allKernels_canonical Kn hq)

/-- The split realization with terminal kernel `qT`. -/
def splitRcT (bc bf : ℕ → WhiteNoiseIndex d) (Kn : NoiseKernel d)
    (qT : C(Space d, WhiteNoiseIndex d)) (p : Coord × Coord) :
    (ℕ → C(Space d, ℝ)) × C(Space d, ℝ) :=
  coordRfT (splitBasis bc bf) Kn qT (splitEquiv.symm p)

theorem measurable_splitRcT (bc bf : ℕ → WhiteNoiseIndex d) (Kn : NoiseKernel d)
    (qT : C(Space d, WhiteNoiseIndex d)) : Measurable (splitRcT bc bf Kn qT) :=
  (measurable_coordRfT _ Kn qT).comp splitEquiv.symm.measurable

theorem coordRfT_eq_splitRcT {c : ℝ} {bc bf : ℕ → WhiteNoiseIndex d}
    (hs : SplitBasisSpec c bc bf) (Kn : NoiseKernel d) {qT : ℕ → C(Space d, WhiteNoiseIndex d)}
    (hq : TermCanonical qT) (n : ℕ) :
    coordRfT (coordBasis d) Kn (qT n) =ᵐ[stdP]
      fun y => splitRcT bc bf Kn (qT n) (splitMapG bc bf y) := by
  filter_upwards [coordRfT_eq_basisChange hs.orth hs.complete Kn hq] with y hy
  rw [hy n, splitRcT, splitMapG, MeasurableEquiv.symm_apply_apply]

theorem ae_split_goodT {c : ℝ} {bc bf : ℕ → WhiteNoiseIndex d} (hs : SplitBasisSpec c bc bf)
    (Kn : NoiseKernel d) {qT : ℕ → C(Space d, WhiteNoiseIndex d)} (hq : TermCanonical qT) :
    ∀ᵐ f ∂stdP, MeasurableSet {a : Coord | ∀ c', CoordGood (splitBasis bc bf)
        (allKernels Kn qT c') (splitEquiv.symm (a, f))} ∧
      stdP {a : Coord | ∀ c', CoordGood (splitBasis bc bf)
        (allKernels Kn qT c') (splitEquiv.symm (a, f))}ᶜ = 0 := by
  obtain ⟨h𝒢, h𝒢c⟩ := coordGoodT_full hs.orth hs.complete Kn hq
  have hg : ∀ᵐ y ∂stdP, y ∈ {y : Coord | ∀ c', CoordGood (splitBasis bc bf)
      (allKernels Kn qT c') y} := mem_ae_iff.2 h𝒢c
  have hmp : MeasurePreserving (fun q : Coord × Coord => splitEquiv.symm q.swap)
      (stdP.prod stdP) stdP :=
    (MeasurePreserving.symm splitEquiv measurePreserving_splitEquiv).comp
      Measure.measurePreserving_swap
  have hpair : ∀ᵐ q ∂(stdP.prod stdP), splitEquiv.symm q.swap ∈
      {y : Coord | ∀ c', CoordGood (splitBasis bc bf) (allKernels Kn qT c') y} :=
    ae_of_ae_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hg)
  filter_upwards [Measure.ae_ae_of_ae_prod hpair] with f hf
  exact ⟨h𝒢.preimage (splitEquiv.symm.measurable.comp measurable_prodMk_right), mem_ae_iff.1 hf⟩

/-- **Coarse covariance for a general terminal kernel.** If the coarse kernel `qc` has the same
pairing as `qT n` with every coarse vector, the split realization is shift covariant in the coarse
coordinates with terminal kernel `qc`, for a.e. fine `f`. -/
theorem splitRcT_covariant {K : ℕ} {bc bf : ℕ → WhiteNoiseIndex d}
    (hs : SplitBasisSpec (cutoffScale K) bc bf) (Kn : NoiseKernel d)
    {qT : ℕ → C(Space d, WhiteNoiseIndex d)} (hq : TermCanonical qT) (n : ℕ)
    (qc : C(Space d, WhiteNoiseIndex d))
    (hqc : ∀ z u, u ∈ coarseSub d (cutoffScale K) → ⟪qT n z, u⟫ = ⟪qc z, u⟫) :
    ∀ᵐ f ∂stdP, S06CoordinateCovariant Kn qc bc (fun a => splitRcT bc bf Kn (qT n) (a, f)) := by
  filter_upwards [ae_split_goodT hs Kn hq] with f ⟨h𝒢, h𝒢c⟩ j
  filter_upwards [ae_exists_joinN_mem h𝒢 h𝒢c j] with a ⟨x₀, hx₀⟩ x
  have key : ∀ c', coordField (splitBasis bc bf) (allKernels Kn qT c')
      (splitEquiv.symm (joinN j x a, f)) = coordField (splitBasis bc bf) (allKernels Kn qT c')
        (splitEquiv.symm (joinN j 0 a, f)) +
        kernelPairing (allKernels Kn qT c') (s06_coordShift bc j x) := by
    intro c'
    have h0 := (split_joinN_good (hx₀ c') 0).1
    have h := (split_joinN_good h0 x).2
    rw [sub_zero] at h
    exact h
  have hu : s06_coordShift bc j x ∈ coarseSub d (cutoffScale K) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hs.mem_c i)
  refine Prod.ext ?_ ?_
  · funext k
    change coordField (splitBasis bc bf) (allKernels Kn qT (Sum.inl k))
      (splitEquiv.symm (joinN j x a, f)) = _
    rw [key (Sum.inl k)]
    ext z
    rfl
  · change coordField (splitBasis bc bf) (allKernels Kn qT (Sum.inr n))
      (splitEquiv.symm (joinN j x a, f)) = _
    rw [key (Sum.inr n)]
    ext z
    change _ + ⟪qT n z, s06_coordShift bc j x⟫ = _ + ⟪qc z, s06_coordShift bc j x⟫
    rw [hqc z _ hu]
    rfl

end PositiveQMetric

#print axioms PositiveQMetric.coordRfT_realization
#print axioms PositiveQMetric.coordRfT_eq_splitRcT
#print axioms PositiveQMetric.splitRcT_covariant
