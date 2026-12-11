import PositiveQMetric.Bridges.IndepRepaired
import PositiveQMetric.S11.NoiseKeeping

/-!
# INDEP-1: fine-block limits from the SV-11.2 noise-keeping extraction

PR-SV-11's noise-keeping coupling `S11.S11LFPPNoiseCoupling p ε I2 I8 N` (`S11/NoiseKeeping.lean`)
retains countably many fine-block coordinates `N.fine n j` of a white-noise model `N` along one
diagonal subsequence, with the model's joint law at every index (`map_law`) and almost-sure
convergence of every coordinate (`ae_tendsto_noise_fine`).

`fineBlockLimitOfNoiseCoupling`: selecting, for every label `i`, countably many retained
coordinates `sel i m` as its block code gives a `FineBlockLimit` on the coupling, as soon as the
blocks of labels with disjoint footprints are independent **in the model** at all large cutoffs
(for the actual fine LFPP coordinates this is SV-12.16's white-noise locality, for example via
`iIndepFun_of_noise_local` and `lfpp_fine_code_noise_local`). Independence passes to the coupling
because each index has the model's joint law (`iIndepFun_of_map_eq`), and then to the limit
(`FineBlockLimit.iIndepFun`).

`intrinsicBlocks_of_noiseCoupling` assembles the repaired input `IntrinsicBlocks` on the coupling;
what remains to be supplied is exactly the decoding regularity and the almost-sure identification
of the decoded limit codes with the constrained fine metrics of the canonical pair (SV-12.13; see
PR-SV-11's `NoiseKeepingIdentify.lean`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace PositiveQMetric.Bridges

open HigherDimLFPP

/-- Mutual independence of measurable functions of one random element only depends on the law
of that element. -/
theorem iIndepFun_of_map_eq {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace S] {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {X : Ω → S} {X' : Ω' → S} (hX : Measurable X)
    (hX' : Measurable X') (hlaw : μ.map X = μ'.map X') (g : ∀ i, S → β i)
    (hg : ∀ i, Measurable (g i)) (h' : iIndepFun (fun i ω => g i (X' ω)) μ') :
    iIndepFun (fun i ω => g i (X ω)) μ := by
  have hG : Measurable (fun s i => g i s) := measurable_pi_iff.mpr hg
  have h'' := (iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => g i (X' ω))
    (fun i => ((hg i).comp hX').aemeasurable)).mp h'
  refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => g i (X ω))
    (fun i => ((hg i).comp hX).aemeasurable)).mpr ?_
  have hjoint : μ.map (fun ω i => g i (X ω)) = μ'.map (fun ω i => g i (X' ω)) := by
    have e1 : (fun ω i => g i (X ω)) = (fun s i => g i s) ∘ X := rfl
    have e2 : (fun ω i => g i (X' ω)) = (fun s i => g i s) ∘ X' := rfl
    rw [e1, e2, ← Measure.map_map hG hX, ← Measure.map_map hG hX', hlaw]
  have hmarg : ∀ i, μ.map (fun ω => g i (X ω)) = μ'.map (fun ω => g i (X' ω)) := by
    intro i
    have e1 : (fun ω => g i (X ω)) = g i ∘ X := rfl
    have e2 : (fun ω => g i (X' ω)) = g i ∘ X' := rfl
    rw [e1, e2, ← Measure.map_map (hg i) hX, ← Measure.map_map (hg i) hX', hlaw]
  rw [hjoint, h'']
  simp_rw [hmarg]

variable {p : Assembly.Parameters} {ε : ℕ → Scale} {I2 : S11.S11Prop112 p ε}
  {I8 : S11.S11Prop82 p ε} {N : S11.S11NoiseModel p}

/-- **A `FineBlockLimit` on the noise-keeping coupling.** Label `i` reads the retained fine
coordinates `sel i m`; model blocks of labels with disjoint footprints are independent at all
large cutoffs. -/
def fineBlockLimitOfNoiseCoupling (C : S11.S11LFPPNoiseCoupling p ε I2 I8 N) {ι : Type*}
    (foot : ι → Set (Rd p.d)) (sel : ι → ℕ → N.J)
    (hmodel : ∀ (M : ℕ) (κ : Fin M → ι),
      Pairwise (fun j k => Disjoint (foot (κ j)) (foot (κ k))) →
      ∀ᶠ n in atTop, iIndepFun (fun j ω (m : ℕ) => N.fine n (sel (κ j) m) ω) N.PW) :
    FineBlockLimit C.P foot where
  Yn := fun k i x m => C.finek k x (sel i m)
  Y := fun i x m => C.fineLim x (sel i m)
  measurable_Yn := fun i => Eventually.of_forall fun k =>
    measurable_pi_iff.mpr fun m => (measurable_pi_apply (sel i m)).comp (C.measurable_finek k)
  measurable_Y := fun i =>
    measurable_pi_iff.mpr fun m => (measurable_pi_apply (sel i m)).comp C.measurable_fineLim
  tendsto := fun i => by
    filter_upwards [C.ae_tendsto_noise_fine] with x hx
    have hc : Continuous fun f : N.J → ℝ≥0∞ => fun m : ℕ => f (sel i m) :=
      continuous_pi fun m => continuous_apply (sel i m)
    exact (hc.tendsto _).comp hx.2
  indep := fun M κ hdisj => by
    have hφ : Tendsto C.φ atTop atTop := C.mono.tendsto_atTop
    filter_upwards [hφ.eventually (hmodel M κ hdisj)] with k hk
    -- the law of the index-`k` fine coordinates is the model's at cutoff `φ k`
    have hlaw : C.P.map (C.finek k) = N.PW.map (fun ω j => N.fine (C.φ k) j ω) := by
      have h := C.map_law k (F := fun y => y.fine) (S11.measurable_S11NArray_fine _ _ _)
      exact h
    have hmf : Measurable (fun ω j => N.fine (C.φ k) j ω) :=
      measurable_pi_iff.mpr fun j => N.measurable_fine (C.φ k) j
    exact iIndepFun_of_map_eq (C.measurable_finek k) hmf hlaw
      (fun j (f : N.J → ℝ≥0∞) (m : ℕ) => f (sel (κ j) m))
      (fun j => measurable_pi_iff.mpr fun m => measurable_pi_apply (sel (κ j) m)) hk

/-- **The repaired input on the noise-keeping coupling.** Everything except the decoding
regularity and the almost-sure identification of the decoded limit codes is supplied by the
coupling and the model independence. -/
def intrinsicBlocks_of_noiseCoupling (C : S11.S11LFPPNoiseCoupling p ε I2 I8 N)
    (fineD fineE : RatAnnulus p.d → S11.S11NSpace p.d I8.Core N.J → ExtMetric (Fin p.d → ℝ))
    (U : Set (Rd p.d)) (δ : ℝ) (sel : RatAnnulus p.d → ℕ → N.J)
    (hmodel : ∀ (M : ℕ) (κ : Fin M → RatAnnulus p.d),
      Pairwise (fun j k => Disjoint (e24Footprint U δ (κ j).center (κ j).radius)
        (e24Footprint U δ (κ k).center (κ k).radius)) →
      ∀ᶠ n in atTop, iIndepFun (fun j ω (m : ℕ) => N.fine n (sel (κ j) m) ω) N.PW)
    (dA eA : RatAnnulus p.d → FineBlockCode → (Fin p.d → ℝ) → (Fin p.d → ℝ) → ℝ≥0∞)
    (eK : RatAnnulus p.d → FineBlockCode → ℕ → ℕ → (Fin p.d → ℝ) → (Fin p.d → ℝ) → ℝ≥0∞)
    (dA_lsc : ∀ a c, LowerSemicontinuous
      (fun xy : (Fin p.d → ℝ) × (Fin p.d → ℝ) => dA a c xy.1 xy.2))
    (dA_meas : ∀ a, Measurable (fun q : FineBlockCode × ((Fin p.d → ℝ) × (Fin p.d → ℝ)) =>
      dA a q.1 q.2.1 q.2.2))
    (eA_lsc : ∀ a c, LowerSemicontinuous
      (fun xy : (Fin p.d → ℝ) × (Fin p.d → ℝ) => eA a c xy.1 xy.2))
    (eA_meas : ∀ a, Measurable (fun q : FineBlockCode × ((Fin p.d → ℝ) × (Fin p.d → ℝ)) =>
      eA a q.1 q.2.1 q.2.2))
    (eK_cont : ∀ a c j n, Continuous
      (fun xy : (Fin p.d → ℝ) × (Fin p.d → ℝ) => eK a c j n xy.1 xy.2))
    (eK_meas : ∀ a j n, Measurable (fun q : FineBlockCode × ((Fin p.d → ℝ) × (Fin p.d → ℝ)) =>
      eK a q.1 j n q.2.1 q.2.2))
    (eK_mono : ∀ a c j x y, Monotone (fun n => eK a c j n x y))
    (ident : ∀ a : RatAnnulus p.d, ∀ᵐ x ∂C.P,
      (∀ u v, dA a (fun m => C.fineLim x (sel a m)) u v = LQGMetric.MetricGeometry.internalEDist
        ((fineD a x).pt '' S14.testBand (WithLp.ofLp a.center) a.radius) ((fineD a x).pt u)
        ((fineD a x).pt v)) ∧
      (∀ u v, eA a (fun m => C.fineLim x (sel a m)) u v = LQGMetric.MetricGeometry.internalEDist
        ((fineE a x).pt '' S14.testBand (WithLp.ofLp a.center) a.radius) ((fineE a x).pt u)
        ((fineE a x).pt v)) ∧
      (∀ j u v, eKlim (eK a (fun m => C.fineLim x (sel a m))) j u v =
        LQGMetric.MetricGeometry.internalEDist
          ((fineE a x).pt '' workingExhaustion (WithLp.ofLp a.center) a.radius j)
          ((fineE a x).pt u) ((fineE a x).pt v))) :
    IntrinsicBlocks C.P fineD fineE U δ where
  blocks := fineBlockLimitOfNoiseCoupling C _ sel hmodel
  dA := dA
  eA := eA
  eK := eK
  dA_lsc := dA_lsc
  dA_meas := dA_meas
  eA_lsc := eA_lsc
  eA_meas := eA_meas
  eK_cont := eK_cont
  eK_meas := eK_meas
  eK_mono := eK_mono
  ident := ident

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.iIndepFun_of_map_eq
#print axioms PositiveQMetric.Bridges.fineBlockLimitOfNoiseCoupling
#print axioms PositiveQMetric.Bridges.intrinsicBlocks_of_noiseCoupling
