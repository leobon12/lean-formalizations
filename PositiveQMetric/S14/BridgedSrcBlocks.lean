import PositiveQMetric.S14.BridgedSrcNoise
import PositiveQMetric.S14.BridgedRational
import PositiveQMetric.Bridges.IndepNoiseInstance

/-!
# Fine-label independence of the two conditional replicas, in array form (INDEP-1 F1, F9)

On the replica space of a source-model coupling `C` (`S11.SrcCoupling`), the SV-14.17 fine labels
of the two replicas are read off INDEP-1's per-annulus fine blocks of the two samples
(`SrcCoupling.annulusBlocks`), interleaved into one block code. This replaces the literal
`MixedSuccess` reading of round 3's `I09ReplicaFineBlocksInput` (INDEP-1 finding F1) by the
array decoding of `Bridges.ArrayBlocks`.

* `SrcCompleteBlocksInput C`: Proposition 12.17's complete blocks on the coupling for every
  finite family of rational annuli with disjoint footprints (local noise of each block,
  complementary noise, noise recovery, independence). This is the content of INDEP-1's finding
  F9 (multi-scale stage noise).
* `replicaArrayBlocks`: `Bridges.ArrayBlocks` on the replica space for the two regularized
  replicas, the coarse field deleted at each rational annulus being the shared limiting noise's
  coarse correction. Independence comes from `replica_iIndepFun_blocks`; the identification of
  each replica is INDEP-1's `blockArray_ident` at the replica's own sample.
* `srcCoarse_increment_ae`, `coarseDec_increment_ae`: the source model's coarse corrections have
  E-24's coarse increments (`e24CoarseVector`), so the shared coarse field is an E-24 coarse
  field of the shared white noise at dyadic radii.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly
open HigherDimLFPP (Rd)

/-! ### Interleaving two block codes -/

/-- Two block codes in one (even and odd coordinates). -/
def interleave (c₁ c₂ : FineBlockCode) : FineBlockCode :=
  fun n => if n % 2 = 0 then c₁ (n / 2) else c₂ (n / 2)

def evenPart (c : FineBlockCode) : FineBlockCode := fun k => c (2 * k)

def oddPart (c : FineBlockCode) : FineBlockCode := fun k => c (2 * k + 1)

theorem evenPart_interleave (c₁ c₂ : FineBlockCode) : evenPart (interleave c₁ c₂) = c₁ := by
  funext k
  simp [evenPart, interleave]

theorem oddPart_interleave (c₁ c₂ : FineBlockCode) : oddPart (interleave c₁ c₂) = c₂ := by
  funext k
  simp only [oddPart, interleave]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [h1, h2]

theorem measurable_interleave : Measurable fun c : FineBlockCode × FineBlockCode =>
    interleave c.1 c.2 := by
  refine measurable_pi_iff.mpr fun n => ?_
  by_cases h : n % 2 = 0
  · simp only [interleave, h, ↓reduceIte]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [interleave, h, ↓reduceIte]
    exact (measurable_pi_apply _).comp measurable_snd

theorem measurable_evenPart : Measurable evenPart :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem measurable_oddPart : Measurable oddPart :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

/-! ### The coarse corrections are E-24 coarse fields -/

theorem wnsPt_sub_eq_e24CoarseVector {d : ℕ} [NeZero d] (K : NoiseKernel d) (b : Scale)
    (x z : Space d) :
    KernelBand.wnsPt K b.1 x - KernelBand.wnsPt K b.1 z = e24CoarseVector K b x z := by
  have hx := KernelBand.wnsPt_sub_origin K b x
  have hz := KernelBand.wnsPt_sub_origin K b z
  rw [coarseVector_eq_bandVecM] at hx hz
  have e : KernelBand.wnsPt K b.1 x - KernelBand.wnsPt K b.1 z =
      (KernelBand.wnsPt K b.1 x - KernelBand.wnsPt K b.1 0) -
        (KernelBand.wnsPt K b.1 z - KernelBand.wnsPt K b.1 0) := by abel
  rw [e, hx, hz]
  exact e24_coarse_sub K b x z 0

variable (d : ℕ) [NeZero d]

/-- The source model's coarse corrections have E-24's coarse increments. -/
theorem srcCoarse_increment_ae (s : ℕ) (x z : Space d) :
    (fun ω => srcCoarse d s ω x - srcCoarse d s ω z) =ᵐ[srcP]
      srcW d (e24CoarseVector (srcKernel d) (dyScale s) x z) := by
  filter_upwards [srcY_ae d (dyScale s) x, srcY_ae d (dyScale s) z,
    (srcW_spec d).sub_ae (KernelBand.wnsPt (srcKernel d) (dyScale s).1 x)
      (KernelBand.wnsPt (srcKernel d) (dyScale s).1 z)] with ω h1 h2 h3
  simp only [srcCoarse, S13.srcCorr_apply]
  rw [← wnsPt_sub_eq_e24CoarseVector, h3, ← h1, ← h2]
  ring

/-- The decoded coarse corrections of the retained coordinates are E-24 coarse fields of `srcWc`
under the law of the retained coordinates. -/
theorem coarseDec_increment_ae (s : ℕ) (x z : Space d) :
    (fun w => coarseDec d (encPart d s w) x - coarseDec d (encPart d s w) z) =ᵐ[srcNoiseLaw d]
      srcWc d (e24CoarseVector (srcKernel d) (dyScale s) x z) := by
  have hm : Measurable fun w : ℕ → ℝ =>
      coarseDec d (encPart d s w) x - coarseDec d (encPart d s w) z :=
    ((ContinuousMap.measurable_eval x).comp ((measurable_coarseDec).comp
      (continuous_encPart d s).measurable)).sub
      ((ContinuousMap.measurable_eval z).comp ((measurable_coarseDec).comp
        (continuous_encPart d s).measurable))
  have hm2 := measurable_srcWc d (e24CoarseVector (srcKernel d) (dyScale s) x z)
  rw [Filter.EventuallyEq, srcNoiseLaw, ae_map_iff (measurable_srcNoiseVec d).aemeasurable
    (measurableSet_eq_fun hm hm2)]
  filter_upwards [srcCoarse_increment_ae d s x z,
    srcWc_ae d (e24CoarseVector (srcKernel d) (dyScale s) x z)] with ω h1 h2
  have e := srcCoarse_eq_dec d s ω
  rw [← e]
  exact h1.trans h2.symm

/-! ### The replica blocks -/

section Replica

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- **Named input (INDEP-1 finding F9): Proposition 12.17's complete blocks on the coupling.**
For every finite family of rational annuli with pairwise disjoint footprints there are local
noise coordinates `X i` (functions of the limiting noise) and complementary noise `X₀`, from which
the limiting noise is recovered, such that the complete blocks `(X i (W), Y i)` (with `Y i` the
annulus' limiting fine block, `SrcCoupling.annulusBlocks`) are mutually independent and jointly
independent of `X₀ (W)`. -/
def SrcCompleteBlocksInput (C : SrcCoupling p ε I2 I8) (hε : Tendsto ε atTop smallScales)
    {g : ℕ} (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) : Prop :=
  ∀ {n : ℕ} (κ : Fin n → RatAnnulus p.d),
    Pairwise (fun i j => Disjoint
      (e24Footprint (e24WorkRegion p.d) (1 / 64) (κ i).center (κ i).radius)
      (e24Footprint (e24WorkRegion p.d) (1 / 64) (κ j).center (κ j).radius)) →
    ∃ (X : Fin n → (ℕ → ℝ) → ℝ) (X₀ : (ℕ → ℝ) → ℝ) (Ψ : (Fin n → ℝ) × ℝ → (ℕ → ℝ)),
      (∀ i, Measurable (X i)) ∧ Measurable X₀ ∧ Measurable Ψ ∧
      (∀ᵐ s ∂C.P, Ψ ((fun i => X i (C.noiseLim s)), X₀ (C.noiseLim s)) = C.noiseLim s) ∧
      iIndepFun (fun i s => (X i (C.noiseLim s), (SrcCoupling.annulusBlocks C hε hg).Y (κ i) s))
        C.P ∧
      IndepFun (fun s => ((fun i => X i (C.noiseLim s)),
        (fun i => (SrcCoupling.annulusBlocks C hε hg).Y (κ i) s))) (fun s => X₀ (C.noiseLim s)) C.P

/-- The shared coarse correction at the annulus scale `2^{-(radIdx r + g)}`, read off the
retained noise coordinates `w`. -/
def sharedCoarse (g : ℕ) (r : ℝ) (w : ℕ → ℝ) (y : Fin p.d → ℝ) : ℝ :=
  coarseDec p.d (encPart p.d (radIdx r + g) w) (coordEquiv p.d y)

theorem continuous_sharedCoarse (g : ℕ) (r : ℝ) (w : ℕ → ℝ) :
    Continuous (sharedCoarse (p := p) g r w) :=
  (coarseDec p.d (encPart p.d (radIdx r + g) w)).continuous.comp (continuous_coordEquiv p.d)

theorem measurable_sharedCoarse (g : ℕ) (r : ℝ) (y : Fin p.d → ℝ) :
    Measurable fun w => sharedCoarse (p := p) g r w y :=
  (ContinuousMap.measurable_eval _).comp
    ((measurable_coarseDec).comp (continuous_encPart p.d _).measurable)

theorem weighted_congr_w {α : Type*} (D : ExtMetric α) {w w' : α → ℝ} (h : w = w')
    (hw : Continuous (w ∘ D.val)) (hw' : Continuous (w' ∘ D.val)) (hp : ∀ x, 0 < w x)
    (hp' : ∀ x, 0 < w' x) : D.weighted w hw hp = D.weighted w' hw' hp' := by
  subst h
  rfl

/-- **`ArrayBlocks` for the two conditional replicas** of a source-model coupling: the block of
a rational annulus interleaves the two samples' fine blocks; the coarse field deleted is the
shared limiting noise's coarse correction at the annulus scale. -/
def replicaArrayBlocks (C : SrcCoupling p ε I2 I8) (hε : Tendsto ε atTop smallScales)
    {g : ℕ} (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) {k₀ : ℕ}
    (hgood : ∀ᵐ x ∂C.P, C.toPairing.base.Good k₀ x)
    (hF9 : SrcCompleteBlocksInput C hε hg)
    (D E : (ℕ → ℝ) × (S11NSpace p.d I8.Core (FIdx p.d) × S11NSpace p.d I8.Core (FIdx p.d)) →
      LSCMetric (Fin p.d → ℝ))
    (hD : ∀ᵐ x ∂S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C), D x = Dfin C x.2.1)
    (hE : ∀ᵐ x ∂S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C), E x = Dfin C x.2.2)
    (G : ℝ → (ℕ → ℝ) × (S11NSpace p.d I8.Core (FIdx p.d) × S11NSpace p.d I8.Core (FIdx p.d)) →
      (Fin p.d → ℝ) → ℝ)
    (hGa : ∀ (a : RatAnnulus p.d) x, G a.radius x = sharedCoarse g a.radius x.1)
    (hGD : ∀ r x, Continuous ((fun y => Real.exp (-p.ξ.1 * G r x y)) ∘ (D x).toExtMetric.val))
    (hGE : ∀ r x, Continuous ((fun y => Real.exp (-p.ξ.1 * G r x y)) ∘ (E x).toExtMetric.val)) :
    ArrayBlocks (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
      (fun a x => (D x).toExtMetric.weighted _ (hGD a.radius x) (fun _ => Real.exp_pos _))
      (fun a x => (E x).toExtMetric.weighted _ (hGE a.radius x) (fun _ => Real.exp_pos _))
      (e24WorkRegion p.d) (1 / 64) where
  blocks :=
    { Yn := fun _ a x => interleave ((SrcCoupling.annulusBlocks C hε hg).Y a x.2.1)
        ((SrcCoupling.annulusBlocks C hε hg).Y a x.2.2)
      Y := fun a x => interleave ((SrcCoupling.annulusBlocks C hε hg).Y a x.2.1)
        ((SrcCoupling.annulusBlocks C hε hg).Y a x.2.2)
      measurable_Yn := fun a => Eventually.of_forall fun _ => measurable_interleave.comp
        ((((SrcCoupling.annulusBlocks C hε hg).measurable_Y a).comp
          (measurable_fst.comp measurable_snd)).prodMk
          (((SrcCoupling.annulusBlocks C hε hg).measurable_Y a).comp
            (measurable_snd.comp measurable_snd)))
      measurable_Y := fun a => measurable_interleave.comp
        ((((SrcCoupling.annulusBlocks C hε hg).measurable_Y a).comp
          (measurable_fst.comp measurable_snd)).prodMk
          (((SrcCoupling.annulusBlocks C hε hg).measurable_Y a).comp
            (measurable_snd.comp measurable_snd)))
      tendsto := fun a => ae_of_all _ fun _ => tendsto_const_nhds
      indep := fun N κ hdisj => Eventually.of_forall fun _ => by
        obtain ⟨X, X₀, Ψ, hX, hX₀, hΨ, hΨN, hind, hind₀⟩ := hF9 κ hdisj
        have := i09_nonempty_space C
        have hrep := replica_iIndepFun_blocks C.P C.measurable_noiseLim hX hX₀ hΨ hΨN
          (fun j => (SrcCoupling.annulusBlocks C hε hg).measurable_Y (κ j)) hind hind₀
        exact hrep.comp (fun _ t => interleave t.2.1 t.2.2)
          (fun _ => measurable_interleave.comp measurable_snd) }
  U0 a := coordEquiv p.d ⁻¹' (U0S a).openSet
  Uj a j := coordEquiv p.d ⁻¹' (UjS a j).openSet
  band_sub a := fun y hy => bandS_subset_U0S a ⟨y, hy, rfl⟩
  U0_sub a := fun y hy => coordEquiv_mem_annRegion.mp (polycube_subset_annRegion a _ hy)
  K_sub a j := fun y hy => exS_subset_UjS a j ⟨y, hy, rfl⟩
  Uj_sub a j := fun y hy => coordEquiv_mem_annRegion.mp (polycube_subset_annRegion a _ hy)
  ΦD0 a c := blockArray g a (U0S a) (evenPart c)
  ΦE0 a c := blockArray g a (U0S a) (oddPart c)
  ΦE a j c := blockArray g a (UjS a j) (oddPart c)
  meas_ΦD0 a := (measurable_blockArray g a _).comp measurable_evenPart
  meas_ΦE0 a := (measurable_blockArray g a _).comp measurable_oddPart
  meas_ΦE a j := (measurable_blockArray g a _).comp measurable_oddPart
  ident a := by
    have hN := C.measurable_noiseLim
    have := i09_nonempty_space C
    have hfa := PositiveQMetric.Bridges.SrcCoupling.ae_fineArray C hε k₀ hgood
    filter_upwards [replica_ae_one C.P hN hgood, replica_ae_two C.P hN hgood,
      replica_ae_one C.P hN hfa, replica_ae_two C.P hN hfa, hD, hE,
      replica_ae_noise_one C.P hN, replica_ae_noise_two C.P hN] with
      x hx1 hx2 hfa1 hfa2 hDx hEx hn1 hn2
    have hw1 : (fun y => Real.exp (-p.ξ.1 * G a.radius x y)) =
        fun y => Real.exp (-p.ξ.1 * Gfin C g a.radius x.2.1 y) := by
      funext y
      rw [hGa a x]
      simp only [sharedCoarse, Gfin, SrcCoupling.Glim, hn1]
    have hw2 : (fun y => Real.exp (-p.ξ.1 * G a.radius x y)) =
        fun y => Real.exp (-p.ξ.1 * Gfin C g a.radius x.2.2 y) := by
      funext y
      rw [hGa a x]
      simp only [sharedCoarse, Gfin, SrcCoupling.Glim, hn2]
    have hG1 : Continuous ((fun y => Real.exp (-p.ξ.1 * Gfin C g a.radius x.2.1 y)) ∘
        (D x).toExtMetric.val) := hw1 ▸ hGD a.radius x
    have hG2 : Continuous ((fun y => Real.exp (-p.ξ.1 * Gfin C g a.radius x.2.2 y)) ∘
        (E x).toExtMetric.val) := hw2 ▸ hGE a.radius x
    have e1 := weighted_congr_w (D x).toExtMetric hw1 (hGD a.radius x) hG1
      (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    have e2 := weighted_congr_w (E x).toExtMetric hw2 (hGE a.radius x) hG2
      (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    have key1 := fun (V : RationalPolycube p.d) (hV : V.openSet ⊆ annRegion a) =>
      blockArray_ident C hε hg x.2.1 hx1 hfa1 (D x) hDx a hG1 V hV
    have key2 := fun (V : RationalPolycube p.d) (hV : V.openSet ⊆ annRegion a) =>
      blockArray_ident C hε hg x.2.2 hx2 hfa2 (E x) hEx a hG2 V hV
    refine ⟨fun x' hx' y' hy' => ?_, fun x' hx' y' hy' => ?_, fun j x' hx' y' hy' => ?_⟩
    · rw [evenPart_interleave, e1]
      exact key1 _ (polycube_subset_annRegion a _) x' y' hx' hy'
    · rw [oddPart_interleave, e2]
      exact key2 _ (polycube_subset_annRegion a _) x' y' hx' hy'
    · rw [oddPart_interleave, e2]
      exact key2 _ (polycube_subset_annRegion a _) x' y' hx' hy'

end Replica

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.oddPart_interleave
#print axioms PositiveQMetric.S14.wnsPt_sub_eq_e24CoarseVector
#print axioms PositiveQMetric.S14.coarseDec_increment_ae
#print axioms PositiveQMetric.S14.replicaArrayBlocks
