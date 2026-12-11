import PositiveQMetric.S11.NoiseKeeping
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.FieldPairings
import PositiveQMetric.A112.S11.FieldPairingsAssembly
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S11.NoiseKeeping` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces

local instance instA112_NoiseKeeping_1 {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

attribute [instance] S11NoiseModel.mΩW S11NoiseModel.prob S11NoiseModel.countableJ

variable {p : Parameters} {ε : ℕ → Scale}

/-- The noise-keeping array at cutoff index `n`, on the noise space. -/
def noiseArrayA (N : S11NoiseModel p) (I2 : S11Prop112A p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ)
    (M : ℕ → ℝ) (n : ℕ) (ω : N.ΩW) : S11NArray p.d I8.Core N.J
  | .inl (.inl j) => N.noise j ω
  | .inl (.inr j) => N.fine n j ω
  | .inr i => lfppPArrayA I2 I8 θ M n (N.field ω) i

theorem measurable_noiseArrayA (N : S11NoiseModel p) (I2 : S11Prop112A p ε) (I8 : S11Prop82 p ε)
    (θ : ℕ → I2.Θ) (M : ℕ → ℝ) (n : ℕ) : Measurable (noiseArrayA N I2 I8 θ M n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  rcases i with (j | j) | i
  · exact N.measurable_noise j
  · exact N.measurable_fine n j
  · exact (measurable_pi_apply i).comp
      ((measurable_lfppPArrayA I2 I8 θ M n).comp N.measurable_field)

/-- **SV-11.2 keeping the noise and its fine blocks**: the enhanced coupling on the canonical
standard Borel space, with the joint law of every index equal to the model's law. -/
structure S11LFPPNoiseCouplingA (p : Parameters) (ε : ℕ → Scale) (I2 : S11Prop112A p ε)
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
  law : ∀ k, P.map (fun x => x.1 k) = N.PW.map (noiseArrayA N I2 I8 θ M (φ k))
  /-- Almost-sure convergence of every coordinate. -/
  conv : ∀ᵐ x ∂P, Tendsto x.1 atTop (𝓝 x.2)

attribute [instance] S11LFPPNoiseCouplingA.prob

/-- The noise-keeping coupling exists. -/
theorem exists_lfppNoiseCouplingA (I2 : S11Prop112A p ε) (I8 : S11Prop82 p ε)
    (N : S11NoiseModel p) : Nonempty (S11LFPPNoiseCouplingA p ε I2 I8 N) := by
  classical
  obtain ⟨L, hL, θ, M, hblock⟩ := prop112A_block I2
  let μ : ℕ → ProbabilityMeasure (S11NArray p.d I8.Core N.J) := fun n =>
    ⟨N.PW.map (noiseArrayA N I2 I8 θ M n), inferInstance⟩
  have hmarg (n : ℕ) (i : S11NCoordinate p.d I8.Core N.J) :
      (μ n : Measure (S11NArray p.d I8.Core N.J)).map (fun x => x i) =
        N.PW.map (fun ω => noiseArrayA N I2 I8 θ M n ω i) := by
    change (N.PW.map (noiseArrayA N I2 I8 θ M n)).map _ = _
    rw [Measure.map_map (measurable_pi_apply i) (measurable_noiseArrayA N I2 I8 θ M n)]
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

namespace S11LFPPNoiseCouplingA

variable {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε} {N : S11NoiseModel p}
  (C : S11LFPPNoiseCouplingA p ε I2 I8 N)

/-- Retained noise coordinates at index `k`. -/
def noisek (_ : S11LFPPNoiseCouplingA p ε I2 I8 N) (k : ℕ) (x : S11NSpace p.d I8.Core N.J) :
    ℕ → ℝ := (x.1 k).noise

/-- The limiting noise coordinates. -/
def noiseLim (_ : S11LFPPNoiseCouplingA p ε I2 I8 N) (x : S11NSpace p.d I8.Core N.J) : ℕ → ℝ :=
  x.2.noise

/-- Retained fine-block coordinates at index `k` (cutoff `φ k`). -/
def finek (_ : S11LFPPNoiseCouplingA p ε I2 I8 N) (k : ℕ) (x : S11NSpace p.d I8.Core N.J) :
    N.J → ℝ≥0∞ := (x.1 k).fine

/-- The limiting fine-block coordinates. -/
def fineLim (_ : S11LFPPNoiseCouplingA p ε I2 I8 N) (x : S11NSpace p.d I8.Core N.J) :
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
    C.P.map (fun x => F (x.1 k)) = N.PW.map (fun ω => F (noiseArrayA N I2 I8 C.θ C.M (C.φ k) ω)) := by
  have h1 : (fun x : S11NSpace p.d I8.Core N.J => F (x.1 k)) = F ∘ fun x => x.1 k := rfl
  have h2 : (fun ω => F (noiseArrayA N I2 I8 C.θ C.M (C.φ k) ω)) =
      F ∘ noiseArrayA N I2 I8 C.θ C.M (C.φ k) := rfl
  rw [h1, h2, ← Measure.map_map hF ((measurable_pi_apply k).comp measurable_fst), C.law k,
    Measure.map_map hF (measurable_noiseArrayA N I2 I8 C.θ C.M (C.φ k))]

/-- A relation that holds everywhere on the model at every cutoff holds almost surely at every
index of the coupling (measurable relations only). -/
theorem ae_of_model {R : ℕ → S11NArray p.d I8.Core N.J → Prop}
    (hR : ∀ n, MeasurableSet {x | R n x})
    (hmodel : ∀ n ω, R n (noiseArrayA N I2 I8 C.θ C.M n ω)) :
    ∀ᵐ x ∂C.P, ∀ k, R (C.φ k) (x.1 k) := by
  rw [ae_all_iff]
  intro k
  have h : ∀ᵐ y ∂(C.P.map fun x => x.1 k), R (C.φ k) y := by
    rw [C.law k]
    exact (ae_map_iff (measurable_noiseArrayA N I2 I8 C.θ C.M (C.φ k)).aemeasurable
      (hR (C.φ k))).mpr (ae_of_all _ fun ω => hmodel (C.φ k) ω)
  exact ae_of_ae_map ((measurable_pi_apply k).comp measurable_fst).aemeasurable h

/-- **Projection to the round-4 coupling** on the same standard Borel space. -/
def toPairing : S11LFPPPairingCouplingA p ε I2 I8 where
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
            S11PArray.base y.parr = lfppArrayA p ε I2 I8 C.θ C.M n (y (.inr (some (.inl ())))))
          (fun n => measurableSet_eq_fun
            ((measurable_S11PArray_base _ _).comp (measurable_S11NArray_parr _ _ _))
            ((measurable_lfppArrayA p ε I2 I8 C.θ C.M n).comp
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

end S11LFPPNoiseCouplingA

end PositiveQMetric.S11

