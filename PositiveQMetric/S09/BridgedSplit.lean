import PositiveQMetric.S09.BridgedSplitBasis

/-!
# The coarse × fine split of SV-09.1 for the actual sharp fields (bridged)

This file builds, for every cutoff depth `K`, the data `vc, qc, Rc, split` of
`network_bernstein_actual_sharp` and proves its hypotheses `hvc, hqc, hRcm, hRc, hsp, hsplit`
with no input:

* `splitEquiv : Coord ≃ᵐ Coord × Coord` sends coordinates indexed through
  `splitIndex : ℕ ≃ Fin 2 × ℕ` to the pair (coarse coordinates, fine coordinates); it maps `stdP` to
  `stdP ⊗ stdP` (`measurePreserving_splitEquiv`, from Mathlib's `infinitePi` reindexing and currying);
* `basisChange w y = (coordLim (coordBasis d) (wᵢ) y)ᵢ` reads the canonical white noise in the
  coordinates of another complete orthonormal sequence `w`; it preserves `stdP`, and the canonical
  sharp fields are a.s. the `w`-coordinate fields of it (`coordRf_eq_basisChange`, COORD-1);
* with `w = splitBasisAt d K` (coarse sequence complete in `L²({t ≥ 2^{-K}})`, fine sequence complete
  in its complement), the coarse realization `splitRc Kn n K (a, f)` is, for a.e. fine `f`,
  shift-covariant in the coarse coordinates `a` with the coarse terminal kernel `g_K`
  (`splitRc_covariant`): shifting coarse noise moves `X_n = H_n` by `⟪g_{n,z}, u⟫ = ⟪g_{K,z}, u⟫`
  because the fine increment `g_n - g_K` is orthogonal to the coarse subspace;
* `network_bernstein_actual_split`: Proposition 9.3, (9.8), for the actual sharp fields on the
  paper's probability space, whose only remaining hypotheses are the structural constants and the
  block presentations `hblocks` of the coarse average of this split.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped RealInnerProductSpace NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-! ### The measure-preserving split of the coordinates -/

/-- Split the coordinates into (coarse, fine) along `splitIndex`. -/
def splitEquiv : Coord ≃ᵐ Coord × Coord :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × ℕ => ℝ) splitIndex).trans
    ((MeasurableEquiv.curry (Fin 2) ℕ ℝ).trans (MeasurableEquiv.piFinTwo (fun _ => Coord)))

theorem splitEquiv_symm_apply (a f : Coord) (i : ℕ) :
    splitEquiv.symm (a, f) i = ![a, f] (splitIndex i).1 (splitIndex i).2 := rfl

theorem measurePreserving_splitEquiv : MeasurePreserving splitEquiv stdP (stdP.prod stdP) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × ℕ => ℝ) splitIndex)
      stdP (Measure.infinitePi fun _ : Fin 2 × ℕ => gaussianReal 0 1) :=
    ⟨(MeasurableEquiv.piCongrLeft _ _).measurable,
      Measure.infinitePi_map_piCongrLeft (fun _ : Fin 2 × ℕ => gaussianReal 0 1) splitIndex⟩
  have h2 : MeasurePreserving (MeasurableEquiv.curry (Fin 2) ℕ ℝ)
      (Measure.infinitePi fun _ : Fin 2 × ℕ => gaussianReal 0 1)
      (Measure.infinitePi fun _ : Fin 2 => stdP) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable,
      Measure.infinitePi_map_curry (fun (_ : Fin 2) (_ : ℕ) => gaussianReal 0 1)⟩
  have h3 : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ => Coord))
      (Measure.infinitePi fun _ : Fin 2 => stdP) (stdP.prod stdP) := by
    rw [Measure.infinitePi_eq_pi]
    exact measurePreserving_piFinTwo (fun _ => stdP)
  exact (h3.comp h2).comp h1

/-! ### Change of complete orthonormal sequence -/

/-- The coordinate realization of the sharp fields in a coordinate sequence `w`. -/
def coordRfB (w : ℕ → WhiteNoiseIndex d) (K : NoiseKernel d) (n : ℕ) (y : Coord) :
    (ℕ → C(Space d, ℝ)) × C(Space d, ℝ) :=
  ((fun k => coordField w (sharpKernelMap K k) y), coordField w (sharpKernelMap K n) y)

theorem measurable_coordRfB (w : ℕ → WhiteNoiseIndex d) (K : NoiseKernel d) (n : ℕ) :
    Measurable (coordRfB w K n) :=
  (measurable_pi_iff.2 fun _ => measurable_coordField _ _).prodMk (measurable_coordField _ _)

/-- The `w`-coordinates of the canonical white noise `coordLim (coordBasis d)`. -/
def basisChange (w : ℕ → WhiteNoiseIndex d) (y : Coord) : Coord :=
  fun i => coordLim (coordBasis d) (w i) y

theorem isWhiteNoise_canonical : IsWhiteNoise stdP (coordLim (coordBasis d)) :=
  isWhiteNoise_coordLim orthonormal_coordBasis hasCoordExpansion_coordBasis

theorem measurePreserving_basisChange {w : ℕ → WhiteNoiseIndex d} (hw : Orthonormal ℝ w) :
    MeasurePreserving (basisChange w) stdP stdP :=
  ⟨measurable_pi_iff.2 fun _ => measurable_coordLim _ _,
    (PositiveQMetric.Lit.whiteNoise_orthonormal_hasLaw isWhiteNoise_canonical hw).map_eq⟩

/-- The canonical sharp fields are sharp versions for the canonical white noise. -/
theorem canonical_sharp_ae (K : NoiseKernel d) (k : ℕ) (z : Space d) :
    (fun y => coordField (coordBasis d) (sharpKernelMap K k) y z) =ᵐ[stdP]
      coordLim (coordBasis d) (sharpKernelMap K k z) := by
  rw [sharpKernelMap_apply, bandVector_eq_bandVec]
  exact (isSharpVersion_coordField orthonormal_coordBasis hasCoordExpansion_coordBasis K k).ae_eq z

/-- **Change of coordinates.** Almost surely the canonical sharp fields are the `w`-coordinate fields
of the `w`-coordinates of the canonical white noise. -/
theorem coordRf_eq_basisChange {w : ℕ → WhiteNoiseIndex d} (hw : Orthonormal ℝ w)
    (hws : HasCoordExpansion w) (K : NoiseKernel d) :
    ∀ᵐ y ∂stdP, ∀ n, coordRf K n y = coordRfB w K n (basisChange w y) := by
  obtain ⟨-, hae, -⟩ := exists_coordinateRealization isWhiteNoise_canonical hw hws
    (sharpKernelMap K) (fun k y => coordField (coordBasis d) (sharpKernelMap K k) y)
    (fun k z => canonical_sharp_ae K k z)
  filter_upwards [hae] with y hy n
  exact Prod.ext (funext fun k => (hy k).symm) (hy n).symm

/-- The coordinates good for every sharp kernel have full `stdP`-measure. -/
theorem coordGood_sharp_full {w : ℕ → WhiteNoiseIndex d} (hw : Orthonormal ℝ w)
    (hws : HasCoordExpansion w) (K : NoiseKernel d) :
    MeasurableSet {y : Coord | ∀ k, CoordGood w (sharpKernelMap K k) y} ∧
      stdP {y : Coord | ∀ k, CoordGood w (sharpKernelMap K k) y}ᶜ = 0 :=
  stdP_compl_coordGood_eq_zero isWhiteNoise_canonical hw hws (sharpKernelMap K)
    (fun k y => coordField (coordBasis d) (sharpKernelMap K k) y)
    (fun k z => canonical_sharp_ae K k z)

/-! ### Coarse covariance of the split realization -/

theorem kernelPairing_add (G : C(Space d, WhiteNoiseIndex d)) (u u' : WhiteNoiseIndex d) :
    kernelPairing G (u + u') = kernelPairing G u + kernelPairing G u' := by
  ext z
  simp [inner_add_right]

/-- Changing the first `j` coarse coordinates of a good split point by `x - x₀` keeps it good and
moves the field by the kernel pairing with `∑ (xᵢ - x₀ᵢ) bcᵢ`. -/
theorem split_joinN_good {bc bf : ℕ → WhiteNoiseIndex d} {G : C(Space d, WhiteNoiseIndex d)}
    {j : ℕ} {x₀ : Fin j → ℝ} {a f : Coord}
    (hg : CoordGood (splitBasis bc bf) G (splitEquiv.symm (joinN j x₀ a, f))) (x : Fin j → ℝ) :
    CoordGood (splitBasis bc bf) G (splitEquiv.symm (joinN j x a, f)) ∧
      coordField (splitBasis bc bf) G (splitEquiv.symm (joinN j x a, f)) =
        coordField (splitBasis bc bf) G (splitEquiv.symm (joinN j x₀ a, f)) +
          kernelPairing G (s06_coordShift bc j (x - x₀)) := by
  classical
  set D : Coord := fun i => if h : i < j then x ⟨i, h⟩ - x₀ ⟨i, h⟩ else 0 with hD
  set δ : Coord := splitEquiv.symm (D, 0) with hδdef
  have hδval : ∀ i, δ i = ![D, (0 : Coord)] (splitIndex i).1 (splitIndex i).2 := fun i => rfl
  have hsum : splitEquiv.symm (joinN j x a, f) = splitEquiv.symm (joinN j x₀ a, f) + δ := by
    funext i
    rw [Pi.add_apply, splitEquiv_symm_apply, splitEquiv_symm_apply, hδval, joinN_eq_add j x x₀ a]
    obtain ⟨b, k⟩ := splitIndex i
    fin_cases b <;> simp [hD]
  have hsupp : ∀ i, δ i ≠ 0 → ∃ k < j, splitIndex i = (0, k) := by
    intro i hi
    rw [hδval] at hi
    rcases hs : splitIndex i with ⟨b, k⟩
    rw [hs] at hi
    fin_cases b
    · refine ⟨k, ?_, rfl⟩
      by_contra hk
      apply hi
      simp [hD, hk]
    · simp at hi
  set J : ℕ := (Finset.range j).sup (fun k => splitIndex.symm (0, k)) + 1 with hJ
  have hidx : ∀ k < j, splitIndex.symm (0, k) < J := by
    intro k hk
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun k => splitIndex.symm (0, k))
      (Finset.mem_range.2 hk))
  have hδJ : ∀ i, J ≤ i → δ i = 0 := by
    intro i hi
    by_contra h
    obtain ⟨k, hk, hs⟩ := hsupp i h
    have := hidx k hk
    rw [← hs, Equiv.symm_apply_apply] at this
    omega
  obtain ⟨hgood, hfield⟩ := coordGood_add hg δ hδJ
  have hshift : ∑ i ∈ Finset.range J, δ i • splitBasis bc bf i = s06_coordShift bc j (x - x₀) := by
    have himg : (Finset.range j).image (fun k => splitIndex.symm (0, k)) ⊆ Finset.range J := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_range.2 (hidx k (Finset.mem_range.1 hk))
    rw [← Finset.sum_subset himg (fun i _ hi => by
      by_cases h : δ i = 0
      · rw [h, zero_smul]
      · exfalso
        obtain ⟨k, hk, hs⟩ := hsupp i h
        apply hi
        refine Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, ?_⟩
        rw [← hs, Equiv.symm_apply_apply])]
    rw [Finset.sum_image (fun k _ l _ hkl => by
      have := congrArg Prod.snd (splitIndex.symm.injective hkl)
      exact this)]
    rw [s06_coordShift, ← Fin.sum_univ_eq_sum_range (fun k => δ (splitIndex.symm (0, k)) •
      splitBasis bc bf (splitIndex.symm (0, k)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hδval, splitBasis, Equiv.apply_symm_apply]
    simp [hD, k.isLt]
  rw [hsum]
  rw [hshift] at hfield
  exact ⟨hgood, hfield⟩

/-! ### The split data at depth `K` -/

/-- The cutoff scale `2^{-K}`. -/
def cutoffScale (K : ℕ) : ℝ := (2 : ℝ) ^ (-(K : ℝ))

/-- The coarse sequence at depth `K`: complete in `L²({t ≥ 2^{-K}})`. -/
def coarseBasisAt (d K : ℕ) : ℕ → WhiteNoiseIndex d := coarseBasis d (cutoffScale K)

/-- The adapted complete orthonormal sequence at depth `K`. -/
def splitBasisAt (d K : ℕ) : ℕ → WhiteNoiseIndex d :=
  splitBasis (coarseBasis d (cutoffScale K)) (fineBasis d (cutoffScale K))

/-- The split map at depth `K`: canonical coordinates → (coarse, fine) coordinates. -/
def splitMap (d K : ℕ) (y : Coord) : Coord × Coord := splitEquiv (basisChange (splitBasisAt d K) y)

/-- The coarse realization at depth `K` (fields `H_k` and terminal `X_n = H_n`). -/
def splitRc (Kn : NoiseKernel d) (n K : ℕ) (p : Coord × Coord) :
    (ℕ → C(Space d, ℝ)) × C(Space d, ℝ) :=
  coordRfB (splitBasisAt d K) Kn n (splitEquiv.symm p)

theorem measurable_splitRc (Kn : NoiseKernel d) (n K : ℕ) : Measurable (splitRc Kn n K) :=
  (measurable_coordRfB _ Kn n).comp splitEquiv.symm.measurable

theorem measurePreserving_splitMap (K : ℕ) :
    MeasurePreserving (splitMap d K) stdP (stdP.prod stdP) :=
  measurePreserving_splitEquiv.comp
    (measurePreserving_basisChange (coarseBasis_spec (d := d) (cutoffScale K)).2.2.2.2.1)

/-- **`hsplit`**: the full-field realization factors through the split. -/
theorem coordRf_eq_splitRc (Kn : NoiseKernel d) (n K : ℕ) :
    coordRf Kn n =ᵐ[stdP] fun y => splitRc Kn n K (splitMap d K y) := by
  have hs := coarseBasis_spec (d := d) (cutoffScale K)
  filter_upwards [coordRf_eq_basisChange hs.2.2.2.2.1 hs.2.2.2.2.2 Kn] with y hy
  rw [hy n, splitRc, splitMap, MeasurableEquiv.symm_apply_apply]
  rfl

/-- For almost every fine coordinate `f`, the coarse coordinates `a` for which the split point is
good for every sharp kernel have full measure. -/
theorem ae_split_good (Kn : NoiseKernel d) (K : ℕ) :
    ∀ᵐ f ∂stdP, MeasurableSet {a : Coord | ∀ k, CoordGood (splitBasisAt d K)
        (sharpKernelMap Kn k) (splitEquiv.symm (a, f))} ∧
      stdP {a : Coord | ∀ k, CoordGood (splitBasisAt d K)
        (sharpKernelMap Kn k) (splitEquiv.symm (a, f))}ᶜ = 0 := by
  have hs := coarseBasis_spec (d := d) (cutoffScale K)
  obtain ⟨h𝒢, h𝒢c⟩ := coordGood_sharp_full hs.2.2.2.2.1 hs.2.2.2.2.2 Kn
  have hg : ∀ᵐ y ∂stdP, y ∈ {y : Coord | ∀ k, CoordGood (splitBasisAt d K)
      (sharpKernelMap Kn k) y} := mem_ae_iff.2 h𝒢c
  have hmp : MeasurePreserving (fun q : Coord × Coord => splitEquiv.symm q.swap)
      (stdP.prod stdP) stdP :=
    (MeasurePreserving.symm splitEquiv measurePreserving_splitEquiv).comp
      Measure.measurePreserving_swap
  have hpair : ∀ᵐ q ∂(stdP.prod stdP), splitEquiv.symm q.swap ∈
      {y : Coord | ∀ k, CoordGood (splitBasisAt d K) (sharpKernelMap Kn k) y} :=
    ae_of_ae_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hg)
  filter_upwards [Measure.ae_ae_of_ae_prod hpair] with f hf
  refine ⟨h𝒢.preimage (splitEquiv.symm.measurable.comp measurable_prodMk_right), ?_⟩
  exact mem_ae_iff.1 hf

/-- **`hRc`**: for almost every fine `f`, the coarse realization is shift-covariant in the coarse
coordinates, with the coarse terminal kernel `g_K`. -/
theorem splitRc_covariant (Kn : NoiseKernel d) {n K : ℕ} (hKn : K ≤ n) :
    ∀ᵐ f ∂stdP, S06CoordinateCovariant Kn (sharpKernelMap Kn K) (coarseBasisAt d K)
      (fun a => splitRc Kn n K (a, f)) := by
  have hs := coarseBasis_spec (d := d) (cutoffScale K)
  filter_upwards [ae_split_good Kn K] with f ⟨h𝒢, h𝒢c⟩ j
  filter_upwards [ae_exists_joinN_mem h𝒢 h𝒢c j] with a ⟨x₀, hx₀⟩ x
  have h0 : ∀ k, CoordGood (splitBasisAt d K) (sharpKernelMap Kn k)
      (splitEquiv.symm (joinN j 0 a, f)) := fun k => (split_joinN_good (hx₀ k) 0).1
  have key : ∀ k, coordField (splitBasisAt d K) (sharpKernelMap Kn k)
      (splitEquiv.symm (joinN j x a, f)) = coordField (splitBasisAt d K) (sharpKernelMap Kn k)
        (splitEquiv.symm (joinN j 0 a, f)) +
        kernelPairing (sharpKernelMap Kn k) (s06_coordShift (coarseBasisAt d K) j x) := by
    intro k
    have h := (split_joinN_good (h0 k) x).2
    rw [sub_zero] at h
    exact h
  refine Prod.ext ?_ ?_
  · funext k
    change coordField (splitBasisAt d K) (sharpKernelMap Kn k) (splitEquiv.symm (joinN j x a, f)) = _
    rw [key k]
    ext z
    rfl
  · change coordField (splitBasisAt d K) (sharpKernelMap Kn n) (splitEquiv.symm (joinN j x a, f)) = _
    rw [key n]
    ext z
    change _ + ⟪sharpKernelMap Kn n z, s06_coordShift (coarseBasisAt d K) j x⟫ =
      _ + ⟪sharpKernelMap Kn K z, s06_coordShift (coarseBasisAt d K) j x⟫
    congr 1
    have hu : s06_coordShift (coarseBasisAt d K) j x ∈ coarseSub d (cutoffScale K) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hs.2.1 i)
    have h := Submodule.inner_left_of_mem_orthogonal hu
      (sharpKernelMap_sub_mem_orthogonal Kn hKn z)
    rw [inner_sub_left, sub_eq_zero] at h
    exact h

/-! ### Proposition 9.3 for the actual sharp fields -/

/-- **Proposition 9.3, (9.8), for the actual sharp fields on the paper's probability space, with
the coarse × fine split built.** The full-field realization is COORD-1's and the split of SV-09.1
is `splitMap`/`splitRc` (no input). The remaining hypothesis is the per-block data `hblocks`
(`S09BlockPresentation`) of the coarse average of this split. -/
theorem network_bernstein_actual_split [NeZero d] (Kn : NoiseKernel d) {CW cI ξ α : ℝ}
    (hCW : 0 ≤ CW) (hcI : 0 < cI)
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (Cs : ℕ → Scale)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W Kn (k : ℝ≥0) (fun x ω => H k ω x))
    {C H₀ aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ)
    (haT : 0 < aT) (hξ : 0 < ξ) (hH₀ : 0 ≤ H₀) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 ≤ Bx) (hAco : 1 ≤ Aco)
    (hEexp : 0 ≤ Eexp)
    (hblocks : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09BlockPresentation stdP
        (coarseAverage stdP (fun p => s06_logRatioF T ξ α m n (Cs n) lam (splitRc Kn n K p)))
        (∫ y, s06_logRatioF T ξ α m n (Cs n) lam (coordRf Kn n y) ∂stdP)
        (R n) (1 + Real.log (R n)) lam.val m K L (Cs n).val C H₀ aT ξ k N gc Eexp Θ carm
        Dδ Bx Cent Aco qo) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (R n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Real.log (s06_fieldF T ξ α (fun k => H k ω) (H n ω) m n (Cs n) lam) -
              ∫ ω', Real.log (s06_fieldF T ξ α (fun k => H k ω') (H n ω') m n (Cs n) lam) ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (R n) + lam.val ^ 2 + t))) := by
  have hqc : ∀ (n K : ℕ) (x : Space d),
      ‖sharpKernelMap Kn K x‖ ^ 2 ≤ (1 : ℝ) * ((K : ℝ) + 1) := by
    intro n K x
    rw [norm_sharpKernelMap_sq, one_mul]
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  exact network_bernstein_actual_sharp Kn hCW hcI le_rfl stdP R hR Cs InFamily hfam
    (fun _ K => coarseBasisAt d K)
    (fun _ K => (coarseBasis_spec (d := d) (cutoffScale K)).1)
    (fun _ K => sharpKernelMap Kn K) hqc
    (fun n K => splitRc Kn n K) (fun n K => measurable_splitRc Kn n K)
    (fun n K hKn => splitRc_covariant Kn hKn)
    (fun _ K => splitMap d K) (fun _ K _ => measurePreserving_splitMap K)
    (fun n K _ => coordRf_eq_splitRc Kn n K)
    hW H hsharp C₀ L₀ haT hξ hH₀ hqo hN hk hqrate hcarm hΘ hDδ hBx hAco hEexp hblocks

end PositiveQMetric

#print axioms PositiveQMetric.measurePreserving_splitEquiv
#print axioms PositiveQMetric.coordRf_eq_basisChange
#print axioms PositiveQMetric.split_joinN_good
#print axioms PositiveQMetric.coordRf_eq_splitRc
#print axioms PositiveQMetric.splitRc_covariant
#print axioms PositiveQMetric.network_bernstein_actual_split
