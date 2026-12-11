import PositiveQMetric.S11.FieldPairingsAssembly

/-!
# SV-11.2 keeping the white noise and its fine blocks, on a standard Borel space

SV-11.2, paper §12.2, text lines 2217–2231, with the retention required by Proposition 12.17's proof
(pp. 49–50, text lines 2621–2657: "Retain these restrictions, fine buffered coordinates,
complementary noise, and the smooth coarse correction in A.6's enhanced joint extraction").

The round-2–4 couplings keep the field copies only. Here the enhanced array also carries:
* countably many real **noise coordinates** `W(e_j)` (any countable family; for example a family
  whose span is dense, or the restriction coordinates of the fine footprints of SV-12.16);
* countably many `[0,∞]`-valued **fine-block coordinates** at every cutoff index `n` (for example
  the fine-field LFPP codes in the working buffers of SV-12.16).

They are taken on a white-noise model of the field (`S11NoiseModel`: a probability space, the noise
coordinates, a field realization with the field law, the fine-block coordinates). Proposition 11.2's
own white-noise realization gives one (`S11Prop112.noiseModel`). All coordinates are extracted along
one diagonal subsequence (A.6). The **joint law** of noise coordinates, fine coordinates, field,
I08 field copy and the whole round-2 array at index `k` is exactly the model's law at cutoff
`φ k` (`S11LFPPNoiseCoupling.law`).

The coupling lives on the explicit Polish space `(ℕ → array) × array` with the pushforward law
(`S11NSpace`). It is therefore **standard Borel** (`instStandardBorelNSpace`), as Proposition
12.17's conditional kernels require. The convergence event is a Borel set there
(`measurableSet_convergent`).

* `S11LFPPNoiseCoupling.toPairing`: the projection to the round-4 coupling (and through `.base` to
  the round-2 `S11LFPPCoupling`), on the same standard Borel space, so every earlier theorem applies
  (realization, cube coordinates, S16 adapter, test pairings, `Assembly.IsCoupledLimit`).
* `noiseLim_field_law`: the limiting noise coordinates and the limiting field have the model's joint
  law of (noise, field).
* `s11_lfpp_construction_noise`: the round-3/4 construction together with the retained noise and
  fine blocks, the joint law, and the standard Borel space.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces

local instance {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

/-! ### Convergence events are Borel; couplings move to a standard Borel space -/

/-- In a second-countable space, the set of convergent pairs (sequence, limit) is Borel. -/
theorem measurableSet_convergent {A : Type*} [TopologicalSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [OpensMeasurableSpace A] :
    MeasurableSet {x : (ℕ → A) × A | Tendsto x.1 atTop (𝓝 x.2)} := by
  have hB := isBasis_countableBasis A
  have hset : {x : (ℕ → A) × A | Tendsto x.1 atTop (𝓝 x.2)} =
      ⋂ U ∈ countableBasis A,
        ({x : (ℕ → A) × A | x.2 ∈ U}ᶜ ∪ ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {x | x.1 n ∈ U}) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_iUnion]
    rw [hB.nhds_hasBasis.tendsto_right_iff]
    simp only [eventually_atTop, and_imp]
    constructor
    · intro h U hU
      by_cases hx : x.2 ∈ U
      · right
        obtain ⟨N, hN⟩ := h U hU hx
        exact ⟨N, fun n hn => hN n hn⟩
      · exact Or.inl hx
    · intro h U hU hx
      rcases h U hU with h | ⟨N, hN⟩
      · exact absurd hx h
      · exact ⟨N, fun n hn => hN n hn⟩
  rw [hset]
  refine MeasurableSet.biInter (countable_countableBasis A) fun U hU => ?_
  have hUo : IsOpen U := hB.isOpen hU
  refine (MeasurableSet.compl ?_).union
    (MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_)
  · exact measurable_snd hUo.measurableSet
  · exact ((measurable_pi_apply n).comp measurable_fst) hUo.measurableSet

/-- Transport of an almost-surely convergent coupling to the canonical space
`(ℕ → A) × A` with the pushforward law. -/
theorem canonical_coupling {A Ω : Type*} [TopologicalSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [OpensMeasurableSpace A] [MeasurableSpace Ω] (P : Measure Ω)
    (Zk : ℕ → Ω → A) (Z : Ω → A) (hZk : ∀ k, Measurable (Zk k)) (hZ : Measurable Z)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun k => Zk k ω) atTop (𝓝 (Z ω))) :
    (∀ k, (P.map fun ω => ((fun k => Zk k ω), Z ω)).map (fun x => x.1 k) = P.map (Zk k)) ∧
    ((P.map fun ω => ((fun k => Zk k ω), Z ω)).map Prod.snd = P.map Z) ∧
    ∀ᵐ x ∂(P.map fun ω => ((fun k => Zk k ω), Z ω)), Tendsto x.1 atTop (𝓝 x.2) := by
  have hF : Measurable fun ω => ((fun k => Zk k ω), Z ω) :=
    (measurable_pi_iff.mpr hZk).prodMk hZ
  refine ⟨fun k => ?_, ?_, ?_⟩
  · have hm : Measurable (fun x : (ℕ → A) × A => x.1 k) :=
      (measurable_pi_apply k).comp measurable_fst
    rw [Measure.map_map hm hF]
    rfl
  · rw [Measure.map_map measurable_snd hF]
    rfl
  · exact (ae_map_iff hF.aemeasurable measurableSet_convergent).mpr hconv

/-! ### The noise model and the enlarged array -/

/-- A white-noise model of the field: a probability space, countably many noise coordinates, a
field realization with the field law, and countably many fine-block coordinates at every cutoff
index. -/
structure S11NoiseModel (p : Parameters) where
  ΩW : Type
  mΩW : MeasurableSpace ΩW
  PW : Measure ΩW
  prob : IsProbabilityMeasure PW
  /-- Noise coordinates `W(e_j)`. -/
  noise : ℕ → ΩW → ℝ
  measurable_noise : ∀ j, Measurable (noise j)
  /-- The field realized on the noise space. -/
  field : ΩW → Distribution p.d
  measurable_field : Measurable field
  field_law : PW.map field = fieldLaw p
  /-- Index set of the fine-block coordinates. -/
  J : Type
  countableJ : Countable J
  /-- Fine-block coordinates at cutoff index `n`. -/
  fine : ℕ → J → ΩW → ℝ≥0∞
  measurable_fine : ∀ n j, Measurable (fine n j)

attribute [instance] S11NoiseModel.mΩW S11NoiseModel.prob S11NoiseModel.countableJ

/-- Proposition 11.2's white-noise realization of the field, with noise coordinates `W(e_j)` and
given fine-block coordinates. -/
def S11Prop112.noiseModel {p : Parameters} {ε : ℕ → Scale} (I2 : S11Prop112 p ε)
    (e : ℕ → HigherDimLFPP.WN p.d) (J : Type) [Countable J] (fine : ℕ → J → I2.ΩW → ℝ≥0∞)
    (hfine : ∀ n j, Measurable (fine n j)) : S11NoiseModel p where
  ΩW := I2.ΩW
  mΩW := I2.mΩW
  PW := I2.PW
  prob := I2.probW
  noise j := I2.W (e j)
  measurable_noise j := I2.whiteNoise.measurable (e j)
  field := I2.field
  measurable_field := I2.measurable_field
  field_law := I2.field_law
  J := J
  countableJ := inferInstance
  fine := fine
  measurable_fine := hfine

/-- Coordinates: noise (`inl (inl j)`), fine blocks (`inl (inr j)`), and the round-4 array. -/
abbrev S11NCoordinate (d : ℕ) (Core J : Type) := (ℕ ⊕ J) ⊕ S11PCoordinate d Core

/-- Value carriers of the noise-keeping array. -/
def S11NCoordinateValue (d : ℕ) (Core J : Type) : S11NCoordinate d Core J → Type
  | .inl (.inl _) => ℝ
  | .inl (.inr _) => ℝ≥0∞
  | .inr i => S11PCoordinateValue d Core i

instance s11n_topology (d : ℕ) (Core J : Type) (i : S11NCoordinate d Core J) :
    TopologicalSpace (S11NCoordinateValue d Core J i) := by
  rcases i with (_ | _) | i
  · exact inferInstanceAs (TopologicalSpace ℝ)
  · exact inferInstanceAs (TopologicalSpace ℝ≥0∞)
  · exact inferInstanceAs (TopologicalSpace (S11PCoordinateValue d Core i))

instance s11n_measurable (d : ℕ) (Core J : Type) (i : S11NCoordinate d Core J) :
    MeasurableSpace (S11NCoordinateValue d Core J i) := by
  rcases i with (_ | _) | i
  · exact inferInstanceAs (MeasurableSpace ℝ)
  · exact inferInstanceAs (MeasurableSpace ℝ≥0∞)
  · exact inferInstanceAs (MeasurableSpace (S11PCoordinateValue d Core i))

instance s11n_borel (d : ℕ) (Core J : Type) (i : S11NCoordinate d Core J) :
    BorelSpace (S11NCoordinateValue d Core J i) := by
  rcases i with (_ | _) | i
  · exact inferInstanceAs (BorelSpace ℝ)
  · exact inferInstanceAs (BorelSpace ℝ≥0∞)
  · exact inferInstanceAs (BorelSpace (S11PCoordinateValue d Core i))

instance s11n_polish (d : ℕ) (Core J : Type) (i : S11NCoordinate d Core J) :
    PolishSpace (S11NCoordinateValue d Core J i) := by
  rcases i with (_ | _) | i
  · exact inferInstanceAs (PolishSpace ℝ)
  · exact inferInstanceAs (PolishSpace ℝ≥0∞)
  · exact inferInstanceAs (PolishSpace (S11PCoordinateValue d Core i))

/-- The noise-keeping enhanced array. -/
abbrev S11NArray (d : ℕ) (Core J : Type) :=
  ∀ i : S11NCoordinate d Core J, S11NCoordinateValue d Core J i

/-- The canonical (Polish, standard Borel) space of the noise-keeping coupling. -/
abbrev S11NSpace (d : ℕ) (Core J : Type) := (ℕ → S11NArray d Core J) × S11NArray d Core J

instance instStandardBorelNSpace (d : ℕ) (Core J : Type) [Countable Core] [Countable J] :
    StandardBorelSpace (S11NSpace d Core J) := by
  have : ∀ i, StandardBorelSpace (S11NCoordinateValue d Core J i) := fun i => inferInstance
  have : StandardBorelSpace (S11NArray d Core J) := StandardBorelSpace.pi_countable
  have : StandardBorelSpace (ℕ → S11NArray d Core J) := StandardBorelSpace.pi_countable
  exact StandardBorelSpace.prod

/-- The noise coordinates of an array. -/
def S11NArray.noise {d : ℕ} {Core J : Type} (x : S11NArray d Core J) : ℕ → ℝ :=
  fun j => x (.inl (.inl j))

/-- The fine-block coordinates of an array. -/
def S11NArray.fine {d : ℕ} {Core J : Type} (x : S11NArray d Core J) : J → ℝ≥0∞ :=
  fun j => x (.inl (.inr j))

/-- The round-4 part of an array. -/
def S11NArray.parr {d : ℕ} {Core J : Type} (x : S11NArray d Core J) : S11PArray d Core :=
  fun i => x (.inr i)

theorem measurable_S11NArray_noise (d : ℕ) (Core J : Type) :
    Measurable (S11NArray.noise : S11NArray d Core J → ℕ → ℝ) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (.inl (.inl j) : S11NCoordinate d Core J)

theorem measurable_S11NArray_fine (d : ℕ) (Core J : Type) :
    Measurable (S11NArray.fine : S11NArray d Core J → J → ℝ≥0∞) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (.inl (.inr j) : S11NCoordinate d Core J)

theorem measurable_S11NArray_parr (d : ℕ) (Core J : Type) :
    Measurable (S11NArray.parr : S11NArray d Core J → S11PArray d Core) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (.inr i : S11NCoordinate d Core J)

theorem continuous_S11NArray_noise (d : ℕ) (Core J : Type) :
    Continuous (S11NArray.noise : S11NArray d Core J → ℕ → ℝ) :=
  continuous_pi fun j => continuous_apply (.inl (.inl j) : S11NCoordinate d Core J)

theorem continuous_S11NArray_fine (d : ℕ) (Core J : Type) :
    Continuous (S11NArray.fine : S11NArray d Core J → J → ℝ≥0∞) :=
  continuous_pi fun j => continuous_apply (.inl (.inr j) : S11NCoordinate d Core J)

variable {p : Parameters} {ε : ℕ → Scale}

/-- The noise-keeping array at cutoff index `n`, on the noise space. -/
def noiseArray (N : S11NoiseModel p) (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ)
    (M : ℕ → ℝ) (n : ℕ) (ω : N.ΩW) : S11NArray p.d I8.Core N.J
  | .inl (.inl j) => N.noise j ω
  | .inl (.inr j) => N.fine n j ω
  | .inr i => lfppPArray I2 I8 θ M n (N.field ω) i

theorem measurable_noiseArray (N : S11NoiseModel p) (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε)
    (θ : ℕ → I2.Θ) (M : ℕ → ℝ) (n : ℕ) : Measurable (noiseArray N I2 I8 θ M n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  rcases i with (j | j) | i
  · exact N.measurable_noise j
  · exact N.measurable_fine n j
  · exact (measurable_pi_apply i).comp
      ((measurable_lfppPArray I2 I8 θ M n).comp N.measurable_field)

/-! ### The noise-keeping coupling -/

/-- **SV-11.2 keeping the noise and its fine blocks**: the enhanced coupling on the canonical
standard Borel space, with the joint law of every index equal to the model's law. -/
structure S11LFPPNoiseCoupling (p : Parameters) (ε : ℕ → Scale) (I2 : S11Prop112 p ε)
    (I8 : S11Prop82 p ε) (N : S11NoiseModel p) where
  θ : ℕ → I2.Θ
  M : ℕ → ℝ
  L : ℕ
  hL : 1 ≤ L
  block : S11AnnularBlockInput (fieldLaw p) L fun k n z m h => I2.bit (θ k) (M k) n z m h
  φ : ℕ → ℕ
  mono : StrictMono φ
  P : Measure (S11NSpace p.d I8.Core N.J)
  prob : IsProbabilityMeasure P
  /-- The joint law at index `k` is the model's law at cutoff `φ k`. -/
  law : ∀ k, P.map (fun x => x.1 k) = N.PW.map (noiseArray N I2 I8 θ M (φ k))
  /-- Almost-sure convergence of every coordinate. -/
  conv : ∀ᵐ x ∂P, Tendsto x.1 atTop (𝓝 x.2)

attribute [instance] S11LFPPNoiseCoupling.prob

/-- The noise-keeping coupling exists. -/
theorem exists_lfppNoiseCoupling (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε)
    (N : S11NoiseModel p) : Nonempty (S11LFPPNoiseCoupling p ε I2 I8 N) := by
  classical
  obtain ⟨L, hL, θ, M, hblock⟩ := prop112_block I2
  let μ : ℕ → ProbabilityMeasure (S11NArray p.d I8.Core N.J) := fun n =>
    ⟨N.PW.map (noiseArray N I2 I8 θ M n), inferInstance⟩
  have hmarg (n : ℕ) (i : S11NCoordinate p.d I8.Core N.J) :
      (μ n : Measure (S11NArray p.d I8.Core N.J)).map (fun x => x i) =
        N.PW.map (fun ω => noiseArray N I2 I8 θ M n ω i) := by
    change (N.PW.map (noiseArray N I2 I8 θ M n)).map _ = _
    rw [Measure.map_map (measurable_pi_apply i) (measurable_noiseArray N I2 I8 θ M n)]
    rfl
  have htight : ∀ i, IsTightMeasureSet
      (range fun n => (μ n : Measure (S11NArray p.d I8.Core N.J)).map (fun x => x i)) := by
    -- Coordinates whose law does not depend on the cutoff: one fixed law.
    have hconst : ∀ i, (∀ n, (μ n : Measure (S11NArray p.d I8.Core N.J)).map (fun x => x i) =
        (μ 0 : Measure (S11NArray p.d I8.Core N.J)).map (fun x => x i)) →
        IsTightMeasureSet
          (range fun n => (μ n : Measure (S11NArray p.d I8.Core N.J)).map (fun x => x i)) := by
      intro i hi
      apply (isTightMeasureSet_singleton
        (μ := (μ 0 : Measure (S11NArray p.d I8.Core N.J)).map (fun x => x i))).subset
      rintro _ ⟨n, rfl⟩
      exact Set.mem_singleton_iff.mpr (hi n)
    rintro ((j | j) | (_ | (⟨⟩ | s | A | ⟨⟩)))
    · exact hconst _ fun n => by rw [hmarg n, hmarg 0]; rfl
    · have : CompactSpace (S11NCoordinateValue p.d I8.Core N.J (.inl (.inr j))) := by
        change CompactSpace ℝ≥0∞; infer_instance
      exact IsTightMeasureSet.of_compactSpace
    · exact hconst _ fun n => by rw [hmarg n, hmarg 0]; rfl
    · exact hconst _ fun n => by rw [hmarg n, hmarg 0]; rfl
    · have : CompactSpace
          (S11NCoordinateValue p.d I8.Core N.J (.inr (some (.inr (.inl s))))) := by
        change CompactSpace ℝ≥0∞; infer_instance
      exact IsTightMeasureSet.of_compactSpace
    · have : CompactSpace
          (S11NCoordinateValue p.d I8.Core N.J (.inr (some (.inr (.inr (.inl A)))))) := by
        change CompactSpace Bool; infer_instance
      exact IsTightMeasureSet.of_compactSpace
    · have : CompactSpace
          (S11NCoordinateValue p.d I8.Core N.J (.inr (some (.inr (.inr (.inr ())))))) := by
        change CompactSpace (Appendix.EpigraphFun (Space p.d × Space p.d)); infer_instance
      exact IsTightMeasureSet.of_compactSpace
  obtain ⟨φ, hφ, Ω, mΩ, P, hP, Zk, Z, hZk, hZ, hlaw, hconv⟩ :=
    Appendix.lemmaA6_coupledSubsequence_pi μ htight
  obtain ⟨hlawk, -, hconv'⟩ := canonical_coupling P Zk Z hZk hZ hconv
  refine ⟨⟨θ, M, L, hL, hblock, φ, hφ, P.map fun ω => ((fun k => Zk k ω), Z ω),
    inferInstance,
    fun k => ?_, hconv'⟩⟩
  rw [hlawk k, hlaw k]
  rfl

namespace S11LFPPNoiseCoupling

variable {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε} {N : S11NoiseModel p}
  (C : S11LFPPNoiseCoupling p ε I2 I8 N)

/-- Retained noise coordinates at index `k`. -/
def noisek (_ : S11LFPPNoiseCoupling p ε I2 I8 N) (k : ℕ) (x : S11NSpace p.d I8.Core N.J) :
    ℕ → ℝ := (x.1 k).noise

/-- The limiting noise coordinates. -/
def noiseLim (_ : S11LFPPNoiseCoupling p ε I2 I8 N) (x : S11NSpace p.d I8.Core N.J) : ℕ → ℝ :=
  x.2.noise

/-- Retained fine-block coordinates at index `k` (cutoff `φ k`). -/
def finek (_ : S11LFPPNoiseCoupling p ε I2 I8 N) (k : ℕ) (x : S11NSpace p.d I8.Core N.J) :
    N.J → ℝ≥0∞ := (x.1 k).fine

/-- The limiting fine-block coordinates. -/
def fineLim (_ : S11LFPPNoiseCoupling p ε I2 I8 N) (x : S11NSpace p.d I8.Core N.J) :
    N.J → ℝ≥0∞ := x.2.fine

theorem measurable_noisek (k : ℕ) : Measurable (C.noisek k) :=
  (measurable_S11NArray_noise _ _ _).comp ((measurable_pi_apply k).comp measurable_fst)

theorem measurable_noiseLim : Measurable C.noiseLim :=
  (measurable_S11NArray_noise _ _ _).comp measurable_snd

theorem measurable_finek (k : ℕ) : Measurable (C.finek k) :=
  (measurable_S11NArray_fine _ _ _).comp ((measurable_pi_apply k).comp measurable_fst)

theorem measurable_fineLim : Measurable C.fineLim :=
  (measurable_S11NArray_fine _ _ _).comp measurable_snd

/-- Every coordinate of the index-`k` array, pushed through a measurable map, has the law of the
model at cutoff `φ k` (the joint law is preserved). -/
theorem map_law (k : ℕ) {β : Type*} [MeasurableSpace β] {F : S11NArray p.d I8.Core N.J → β}
    (hF : Measurable F) :
    C.P.map (fun x => F (x.1 k)) = N.PW.map (fun ω => F (noiseArray N I2 I8 C.θ C.M (C.φ k) ω)) := by
  have h1 : (fun x : S11NSpace p.d I8.Core N.J => F (x.1 k)) = F ∘ fun x => x.1 k := rfl
  have h2 : (fun ω => F (noiseArray N I2 I8 C.θ C.M (C.φ k) ω)) =
      F ∘ noiseArray N I2 I8 C.θ C.M (C.φ k) := rfl
  rw [h1, h2, ← Measure.map_map hF ((measurable_pi_apply k).comp measurable_fst), C.law k,
    Measure.map_map hF (measurable_noiseArray N I2 I8 C.θ C.M (C.φ k))]

/-- A relation that holds everywhere on the model at every cutoff holds almost surely at every
index of the coupling (measurable relations only). -/
theorem ae_of_model {R : ℕ → S11NArray p.d I8.Core N.J → Prop}
    (hR : ∀ n, MeasurableSet {x | R n x})
    (hmodel : ∀ n ω, R n (noiseArray N I2 I8 C.θ C.M n ω)) :
    ∀ᵐ x ∂C.P, ∀ k, R (C.φ k) (x.1 k) := by
  rw [ae_all_iff]
  intro k
  have h : ∀ᵐ y ∂(C.P.map fun x => x.1 k), R (C.φ k) y := by
    rw [C.law k]
    exact (ae_map_iff (measurable_noiseArray N I2 I8 C.θ C.M (C.φ k)).aemeasurable
      (hR (C.φ k))).mpr (ae_of_all _ fun ω => hmodel (C.φ k) ω)
  exact ae_of_ae_map ((measurable_pi_apply k).comp measurable_fst).aemeasurable h

/-- **Projection to the round-4 coupling** on the same standard Borel space. -/
def toPairing : S11LFPPPairingCoupling p ε I2 I8 where
  base :=
    { θ := C.θ, M := C.M, L := C.L, hL := C.hL, block := C.block, φ := C.φ, mono := C.mono
      Ω := S11NSpace p.d I8.Core N.J, mΩ := inferInstance, P := C.P, prob := C.prob
      Zk := fun k x => (x.1 k).parr.base, Z := fun x => x.2.parr.base
      measurable_Zk := fun k => (measurable_S11PArray_base _ _).comp
        ((measurable_S11NArray_parr _ _ _).comp ((measurable_pi_apply k).comp measurable_fst))
      measurable_Z := (measurable_S11PArray_base _ _).comp
        ((measurable_S11NArray_parr _ _ _).comp measurable_snd)
      field_law := fun k => by
        have h := C.map_law k (F := fun y => y (.inr (some (.inl ()))))
          (measurable_pi_apply (.inr (some (.inl ())) : S11NCoordinate p.d I8.Core N.J))
        refine h.trans ?_
        exact N.field_law
      graph := fun k => by
        have h := C.ae_of_model (R := fun n y =>
            S11PArray.base y.parr = lfppArray p ε I2 I8 C.θ C.M n (y (.inr (some (.inl ())))))
          (fun n => measurableSet_eq_fun
            ((measurable_S11PArray_base _ _).comp (measurable_S11NArray_parr _ _ _))
            ((measurable_lfppArray p ε I2 I8 C.θ C.M n).comp
              (measurable_pi_apply (.inr (some (.inl ())) : S11NCoordinate p.d I8.Core N.J))))
          (fun n ω => rfl)
        exact h.mono fun x hx => hx k
      conv := C.conv.mono fun x hx i =>
        (tendsto_pi_nhds.mp hx) (.inr (some i)) }
  hI k x := x.1 k (.inr none)
  hIlim x := x.2 (.inr none)
  measurable_hI k := (measurable_pi_apply (.inr none : S11NCoordinate p.d I8.Core N.J)).comp
    ((measurable_pi_apply k).comp measurable_fst)
  measurable_hIlim := (measurable_pi_apply (.inr none : S11NCoordinate p.d I8.Core N.J)).comp
    measurable_snd
  hI_eq := by
    have h := C.ae_of_model (R := fun _ y => (y (.inr none) : I08FieldModel p.d) =
        I08FieldModel.ofDist (y (.inr (some (.inl ())))))
      (fun _ => measurableSet_eq_fun
        (measurable_pi_apply (.inr none : S11NCoordinate p.d I8.Core N.J))
        ((I08FieldModel.measurable_ofDist p.d).comp
          (measurable_pi_apply (.inr (some (.inl ())) : S11NCoordinate p.d I8.Core N.J))))
      (fun n ω => rfl)
    filter_upwards [h] with x hx k
    rw [hx k]
    rfl
  hI_conv := C.conv.mono fun x hx => (tendsto_pi_nhds.mp hx) (.inr none)

/-- The projected coupling lives on the standard Borel space. -/
instance standardBorel_toPairing [Countable N.J] :
    StandardBorelSpace C.toPairing.base.Ω := instStandardBorelNSpace p.d I8.Core N.J

theorem toPairing_P : C.toPairing.base.P = C.P := rfl

/-- The field copies of the projection are the retained field coordinates. -/
theorem toPairing_hk (k : ℕ) (x : S11NSpace p.d I8.Core N.J) :
    C.toPairing.base.hk k x = x.1 k (.inr (some (.inl ()))) := rfl

/-- Almost-sure convergence of the noise and fine coordinates. -/
theorem ae_tendsto_noise_fine : ∀ᵐ x ∂C.P,
    Tendsto (fun k => C.noisek k x) atTop (𝓝 (C.noiseLim x)) ∧
      Tendsto (fun k => C.finek k x) atTop (𝓝 (C.fineLim x)) := by
  filter_upwards [C.conv] with x hx
  exact ⟨((continuous_S11NArray_noise _ _ _).tendsto _).comp hx,
    ((continuous_S11NArray_fine _ _ _).tendsto _).comp hx⟩

/-- **Joint law preserved at every index**: (noise, fine blocks at cutoff `φ k`, field). -/
theorem joint_law (k : ℕ) :
    C.P.map (fun x => (C.noisek k x, C.finek k x, C.toPairing.base.hk k x)) =
      N.PW.map (fun ω => ((fun j => N.noise j ω), (fun j => N.fine (C.φ k) j ω), N.field ω)) :=
  C.map_law k (F := fun y => (y.noise, y.fine, y (.inr (some (.inl ())))))
    ((measurable_S11NArray_noise _ _ _).prodMk ((measurable_S11NArray_fine _ _ _).prodMk
      (measurable_pi_apply (.inr (some (.inl ())) : S11NCoordinate p.d I8.Core N.J))))

/-- **The limiting noise and limiting field have the model's joint law.** -/
theorem noiseLim_field_law :
    C.P.map (fun x => (C.noiseLim x, C.toPairing.base.hlim x)) =
      N.PW.map (fun ω => ((fun j => N.noise j ω), N.field ω)) := by
  have hm : Measurable fun y : S11NArray p.d I8.Core N.J =>
      (y.noise, (y (.inr (some (.inl ()))) : Distribution p.d)) :=
    (measurable_S11NArray_noise _ _ _).prodMk
      (measurable_pi_apply (.inr (some (.inl ())) : S11NCoordinate p.d I8.Core N.J))
  have hc : Continuous fun y : S11NArray p.d I8.Core N.J =>
      (y.noise, (y (.inr (some (.inl ()))) : S11NCoordinateValue p.d I8.Core N.J
        (.inr (some (.inl ()))))) :=
    (continuous_S11NArray_noise _ _ _).prodMk (continuous_apply _)
  have hlaw : ∀ k, C.P.map (fun x => ((x.1 k).noise,
      (x.1 k (.inr (some (.inl ()))) : S11NCoordinateValue p.d I8.Core N.J
        (.inr (some (.inl ())))))) =
      ((⟨N.PW.map (fun ω => ((fun j => N.noise j ω),
        (N.field ω : S11NCoordinateValue p.d I8.Core N.J (.inr (some (.inl ())))))),
        inferInstance⟩ : ProbabilityMeasure ((ℕ → ℝ) × S11NCoordinateValue p.d I8.Core N.J
          (.inr (some (.inl ()))))) : Measure _) := fun k => C.map_law k hm
  have h := limit_law_of_ae_tendsto C.P
    (fun k x => ((x.1 k).noise, (x.1 k (.inr (some (.inl ()))) :
      S11NCoordinateValue p.d I8.Core N.J (.inr (some (.inl ()))))))
    (fun x => (x.2.noise, (x.2 (.inr (some (.inl ()))) :
      S11NCoordinateValue p.d I8.Core N.J (.inr (some (.inl ()))))))
    (fun k => hm.comp ((measurable_pi_apply k).comp measurable_fst)) (hm.comp measurable_snd)
    (C.conv.mono fun x hx => (hc.tendsto _).comp hx) _ hlaw
  exact h

end S11LFPPNoiseCoupling

/-- **§§12.1–12.4 for the actual LFPP, keeping the noise and its fine blocks.** For every white-noise
model of the field (for example Proposition 11.2's own, `S11Prop112.noiseModel`), the noise-keeping
coupling exists on a standard Borel space. At every index, the joint law of (noise coordinates,
fine blocks at cutoff `φ k`, field) is the model's law, and the limiting noise and field have the
model's joint law of (noise, field). Its projection carries the whole round-3/4 construction:
almost surely the test pairings converge, and the §§12.1–12.4 realization exists with its prelimit
identification, finite cube coordinates and Proposition 8.2's core estimate; and the assembly's
`IsCoupledLimit` holds for it. -/
theorem s11_lfpp_construction_noise (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p)
    (I3 : S11InternalPointMomentLFPP p) (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε)
    (N : S11NoiseModel p) :
    ∃ (C : S11LFPPNoiseCoupling p ε I2 I8 N) (k₀ : ℕ),
      StandardBorelSpace C.toPairing.base.Ω ∧
      (∀ k, C.P.map (fun x => (C.noisek k x, C.finek k x, C.toPairing.base.hk k x)) =
        N.PW.map (fun ω => ((fun j => N.noise j ω), (fun j => N.fine (C.φ k) j ω), N.field ω))) ∧
      C.P.map (fun x => (C.noiseLim x, C.toPairing.base.hlim x)) =
        N.PW.map (fun ω => ((fun j => N.noise j ω), N.field ω)) ∧
      IsCoupledLimit p (ε ∘ C.φ) (C.toPairing.assemblyCoupling k₀) ∧
      ∀ᵐ x ∂C.P,
        Tendsto (fun k => C.noisek k x) atTop (𝓝 (C.noiseLim x)) ∧
        Tendsto (fun k => C.finek k x) atTop (𝓝 (C.fineLim x)) ∧
        (∀ ψ : Test p.d, Tendsto (fun k => C.toPairing.base.hk k x ψ) atTop
          (𝓝 (C.toPairing.limitField x ψ))) ∧
        ∃ hω : C.toPairing.base.CubeGood k₀ x,
          (∀ k, (C.toPairing.base.realizationAt k₀ x hω.1).Dn k =
            prelimitMetric p (ε (C.φ k)) (C.toPairing.base.hk k x)) ∧
          (∀ z, (C.toPairing.base.realizationAt k₀ x hω.1).metric (parameters_dim_pos p) z =
            C.toPairing.base.epiLim x z) ∧
          FiniteRationalCubeCoordinateInput (C.toPairing.base.realizationAt k₀ x hω.1).Dext ∧
          ∀ c : I8.Core,
            B_PrelimitCoreNetworkInput (C.toPairing.base.realizationAt k₀ x hω.1).Dext
              (I8.Ipre c) (I8.Opre c) (I8.K c) (fun k => I8.α c (C.φ k))
              (fun k => C.toPairing.base.scal k (S11LFPPCoupling.cIdx c) x) := by
  obtain ⟨C⟩ := exists_lfppNoiseCoupling I2 I8 N
  obtain ⟨k₀, hk₀⟩ := C.toPairing.base.ae_cubeGood hQ hε I1 I2c I3
  have hgood : ∀ᵐ x ∂C.toPairing.base.P, C.toPairing.base.Good k₀ x := hk₀.mono fun _ h => h.1
  refine ⟨C, k₀, inferInstance, C.joint_law, C.noiseLim_field_law,
    C.toPairing.isCoupledLimit hε k₀ hgood, ?_⟩
  filter_upwards [C.ae_tendsto_noise_fine, (hk₀ : ∀ᵐ x ∂C.P, _),
    (C.toPairing.ae_tendsto_pairings : ∀ᵐ x ∂C.P, _)] with x hnf hω hpair
  exact ⟨hnf.1, hnf.2, hpair, hω, fun k => rfl,
    C.toPairing.base.realizationAt_metric k₀ x hω.1 _, C.toPairing.base.cubeCoordinates k₀ x hω,
    fun c => C.toPairing.base.realizationAt_core k₀ x hω.1 c⟩

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.measurableSet_convergent
#print axioms PositiveQMetric.S11.exists_lfppNoiseCoupling
#print axioms PositiveQMetric.S11.S11LFPPNoiseCoupling.joint_law
#print axioms PositiveQMetric.S11.S11LFPPNoiseCoupling.noiseLim_field_law
#print axioms PositiveQMetric.S11.s11_lfpp_construction_noise
