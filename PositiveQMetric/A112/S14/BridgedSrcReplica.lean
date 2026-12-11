import PositiveQMetric.S14.BridgedSrcReplica
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Bridges.IndepAnnulusBlocks
import PositiveQMetric.A112.Bridges.IndepFineIdentify
import PositiveQMetric.A112.Bridges.IndepNoiseInstance
import PositiveQMetric.A112.Bridges.IndepNoiseKeeping
import PositiveQMetric.A112.Interfaces.I09Close
import PositiveQMetric.A112.Interfaces.TransferAssembly
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.A112.Interfaces.TransferProjection
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.FieldPairings
import PositiveQMetric.A112.S11.FieldPairingsAssembly
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S11.NoiseKeeping
import PositiveQMetric.A112.S11.NoiseKeepingHstage
import PositiveQMetric.A112.S11.NoiseKeepingHstageFinal
import PositiveQMetric.A112.S11.NoiseKeepingStage
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability
import PositiveQMetric.A112.S14.BridgedSrcBlocks
import PositiveQMetric.A112.S15.BridgedNoiseKernel

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S14.BridgedSrcReplica` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly
open HigherDimLFPP (Rd)

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}

/-- **SV-14.18 on the conditional replicas of a source-model coupling.** -/
theorem i09ReplicaDenseInput_srcA (hd : 3 ≤ p.d) [NeZero p.d] (H : XferS11InputsA p)
    (hε : Tendsto ε atTop smallScales) (C : SrcCouplingA p ε I2 I8) {g : ℕ}
    (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8)
    (hF9 : SrcCompleteBlocksInputA C hε hg)
    (hgerm : S13.SV13_16Input C.P (i09CloseCodeA C))
    (hfull : FullMixedEventBoundOn RatDyadic
      (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernelA C))
      (fun x => LSCMetric.toFin (i09CloseCodeA C x.2.1))
      (fun x => LSCMetric.toFin (i09CloseCodeA C x.2.2)) (fun _ => 1)) :
    I09ReplicaDenseInputA C := by
  classical
  have hne := i09_nonempty_spaceA C
  have hN := C.measurable_noiseLim
  set PR := S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernelA C) with hPR
  -- good samples and the measurable selector
  obtain ⟨α, hα, hgermae⟩ := germInverseHolder_of_SV13_16 C.P (i09CloseCodeA C) hgerm
  have hfacts := i09_close_factsA H hε C
  let Good : Set (S11NSpace p.d I8.Core (srcModel p ε).J) := {s | I09LimitFacts (i09CloseCodeA C s) ∧
    GermInverseHolder ((i09CloseCodeA C s).toExtMetric.comapEquiv (coordEquiv p.d)) α}
  have hGood : ∀ᵐ s ∂C.P, s ∈ Good := hfacts.and hgermae
  let GM : Set (S11NSpace p.d I8.Core (srcModel p ε).J) := (toMeasurable C.P Goodᶜ)ᶜ
  have hGMm : MeasurableSet GM := (measurableSet_toMeasurable _ _).compl
  have hGMsub : GM ⊆ Good := fun s hs => by
    by_contra h
    exact hs (subset_toMeasurable _ _ h)
  have hGMae : ∀ᵐ s ∂C.P, s ∈ GM := by
    have h0 : C.P Goodᶜ = 0 := ae_iff.mp hGood
    rw [ae_iff]
    simpa [GM, measure_toMeasurable] using h0
  obtain ⟨s0, hs0⟩ := hGMae.exists
  let sel : S11NSpace p.d I8.Core (srcModel p ε).J → S11NSpace p.d I8.Core (srcModel p ε).J := fun s =>
    if s ∈ GM then s else s0
  have hselGM : ∀ s, sel s ∈ GM := fun s => by
    by_cases hs : s ∈ GM
    · simp only [sel, hs, ↓reduceIte]
    · simp only [sel, hs, ↓reduceIte]; exact hs0
  have hselid : ∀ s ∈ GM, sel s = s := fun s hs => by simp only [sel, hs, ↓reduceIte]
  let reg : S11NSpace p.d I8.Core (srcModel p ε).J → LSCMetric (Fin p.d → ℝ) := fun s =>
    LSCMetric.toFin (i09CloseCodeA C (sel s))
  have hregL : ∀ s, (reg s).toExtMetric.IsLength := fun s =>
    isLength_toFin _ (hGMsub (hselGM s)).1.1
  have hregV : ∀ s, Continuous (reg s).toExtMetric.val := fun s =>
    continuous_val_toFin _ (hGMsub (hselGM s)).1.2.1
  have hregF : ∀ s, FiniteGeodesics (reg s).toExtMetric := fun s =>
    finiteGeodesics_toFin _ (hGMsub (hselGM s)).1.1 (hGMsub (hselGM s)).1.2.1
  have hregH : ∀ s, GermInverseHolder (reg s).toExtMetric α := fun s => (hGMsub (hselGM s)).2
  let D : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    LSCMetric (Fin p.d → ℝ) := fun x => reg x.2.1
  let E : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    LSCMetric (Fin p.d → ℝ) := fun x => reg x.2.2
  have hae1 : ∀ᵐ x ∂PR, x.2.1 ∈ GM := replica_ae_one C.P hN hGMae
  have hae2 : ∀ᵐ x ∂PR, x.2.2 ∈ GM := replica_ae_two C.P hN hGMae
  have hDeq : ∀ x, x.2.1 ∈ GM → D x = LSCMetric.toFin (i09CloseCodeA C x.2.1) := fun x hx => by
    change LSCMetric.toFin (i09CloseCodeA C (sel x.2.1)) = _
    rw [hselid _ hx]
  have hEeq : ∀ x, x.2.2 ∈ GM → E x = LSCMetric.toFin (i09CloseCodeA C x.2.2) := fun x hx => by
    change LSCMetric.toFin (i09CloseCodeA C (sel x.2.2)) = _
    rw [hselid _ hx]
  have hD : ∀ᵐ x ∂PR, D x = DfinA C x.2.1 := hae1.mono fun x hx => hDeq x hx
  have hE : ∀ᵐ x ∂PR, E x = DfinA C x.2.2 := hae2.mono fun x hx => hEeq x hx
  -- the white noise of the shared coordinates
  have hfst : PR.map Prod.fst = srcNoiseLaw p.d := (replica_map_fst C.P hN).trans C.noiseLim_law
  let WR : HigherDimLFPP.WN p.d →
      (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) → ℝ :=
    fun g' x => srcWc p.d g' x.1
  have hWR : HigherDimLFPP.IsWhiteNoise PR WR :=
    isWhiteNoise_comp_of_map measurable_fst (by rw [hfst]; exact isWhiteNoise_srcWc p.d)
  -- E-24's coarse field: the shared coarse correction at dyadic radii
  obtain ⟨Gv, hGv⟩ := e24_exists_coarseField hWR (srcKernel p.d) (dyScale g)
  let G : ℝ → (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
      (Fin p.d → ℝ) → ℝ := fun r x y =>
    if ∃ n : ℕ, r = (1 / 2 : ℝ) ^ n then sharedCoarseA g r x.1 y
    else if 0 < r then Gv r x y else 0
  have hGc : ∀ r x, Continuous (G r x) := by
    intro r x
    by_cases hdy : ∃ n : ℕ, r = (1 / 2 : ℝ) ^ n
    · simp only [G, hdy, ↓reduceIte]
      exact continuous_sharedCoarseA g r x.1
    · by_cases hr : 0 < r
      · simp only [G, hdy, hr, ↓reduceIte]
        exact (hGv ⟨r, hr⟩).1 x
      · simp only [G, hdy, hr, ↓reduceIte]
        exact continuous_const
  have hGa : ∀ (a : RatAnnulus p.d) x, G a.radius x = sharedCoarseA g a.radius x.1 := by
    intro a x
    have hdy : ∃ n : ℕ, (a.radius : ℝ) = (1 / 2 : ℝ) ^ n := ⟨a.2, rfl⟩
    funext y
    simp only [G, hdy, ↓reduceIte]
  have hcoarse : E24CoarseFieldInput PR WR (srcKernel p.d) (dyScale g) G := by
    intro r
    by_cases hdy : ∃ n : ℕ, r.1 = (1 / 2 : ℝ) ^ n
    · obtain ⟨n, hn⟩ := hdy
      have hdy' : ∃ n : ℕ, r.1 = (1 / 2 : ℝ) ^ n := ⟨n, hn⟩
      refine ⟨fun x => ?_, fun y => ?_, fun xx zz => ?_⟩
      · simp only [G, hdy', ↓reduceIte]
        exact continuous_sharedCoarseA g r.1 x.1
      · simp only [G, hdy', ↓reduceIte]
        exact (measurable_sharedCoarseA g r.1 y).comp measurable_fst
      · have h := coarseDec_increment_ae p.d (n + g) xx zz
        rw [← hfst] at h
        have h' := ae_of_ae_map measurable_fst.aemeasurable h
        have hr : r = ⟨(1 / 2 : ℝ) ^ n, by positivity⟩ := Subtype.ext hn
        subst hr
        have hdy2 : ∃ m : ℕ, (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ m := ⟨n, rfl⟩
        filter_upwards [h'] with x hx
        simp only [G, hdy2, ↓reduceIte, sharedCoarseA, WR, radIdx_pow, dyScale_split]
        exact hx
    · have hr : 0 < r.1 := r.2
      obtain ⟨h1, h2, h3⟩ := hGv r
      refine ⟨fun x => ?_, fun y => ?_, fun xx zz => ?_⟩
      · simp only [G, hdy, hr, ↓reduceIte]
        exact h1 x
      · simp only [G, hdy, hr, ↓reduceIte]
        exact h2 y
      · filter_upwards [h3 xx zz] with x hx
        simp only [G, hdy, hr, ↓reduceIte]
        exact hx
  have hw : ∀ (s : ℝ) r x (M : LSCMetric (Fin p.d → ℝ)), Continuous M.toExtMetric.val →
      Continuous ((fun y => Real.exp (s * G r x y)) ∘ M.toExtMetric.val) :=
    fun s r x M hv => (Real.continuous_exp.comp (continuous_const.mul (hGc r x))).comp hv
  have hGD : ∀ r x, Continuous ((fun y => Real.exp (-p.ξ.1 * G r x y)) ∘ (D x).toExtMetric.val) :=
    fun r x => hw _ r x _ (hregV _)
  have hGE : ∀ r x, Continuous ((fun y => Real.exp (-p.ξ.1 * G r x y)) ∘ (E x).toExtMetric.val) :=
    fun r x => hw _ r x _ (hregV _)
  have hGD' : ∀ r x, Continuous ((fun y => Real.exp (p.ξ.1 * G r x y)) ∘ (D x).toExtMetric.val) :=
    fun r x => hw _ r x _ (hregV _)
  have hGE' : ∀ r x, Continuous ((fun y => Real.exp (p.ξ.1 * G r x y)) ∘ (E x).toExtMetric.val) :=
    fun r x => hw _ r x _ (hregV _)
  -- the array blocks of the two replicas
  obtain ⟨k₀, hk₀⟩ := C.toPairing.base.ae_cubeGood H.hQ hε H.I1 H.I2c H.I3
  have hgood : ∀ᵐ x ∂C.P, C.toPairing.base.Good k₀ x := hk₀.mono fun _ h => h.1
  have hIB := replicaArrayBlocksA C hε hg hgood hF9 D E hD hE G hGa hGD hGE
  -- SV-14.14 on rational annuli for the regularized replicas
  have hfullR : FullMixedEventBoundOn RatDyadic PR D E (fun _ => 1) := by
    intro ε₁ p₀ hε₁ hp₀
    obtain ⟨Kc, hKc, hev⟩ := hfull ε₁ p₀ hε₁ hp₀
    refine ⟨Kc, hKc, fun z r hA hr => ?_⟩
    obtain ⟨ev, hevP, hevS⟩ := hev z r hA hr
    have hbad : PR {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ = 0 := ae_iff.mp (hae1.and hae2)
    refine ⟨ev ∩ {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}, ?_, fun x hx => ?_⟩
    · rw [Set.compl_inter]
      calc PR (evᶜ ∪ {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ)
          ≤ PR evᶜ + PR {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ := measure_union_le _ _
        _ = PR evᶜ := by rw [hbad, add_zero]
        _ ≤ _ := hevP
    · have h := hevS x hx.1
      rw [hDeq x hx.2.1, hEeq x hx.2.2]
      exact h
  have hdens := e24_annularMixedDensityInput_arrays_rat PR WR hWR (srcKernel p.d) (dyScale g)
    (a := 1 / 4) (b := 4) (δ := 1 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (e24WorkRegion p.d) (fun u hu => hu) D E (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun m => by simp [dyadicProfileRatio]) p.ξ.2.le G hGD hGE hGD' hGE'
    (fun x => hregL _) (fun x => hregL _) (fun x => hregV _) (fun x => hregV _)
    (fun _ _ => one_pos) hfullR hcoarse hIB
  have hgeom : ∀ᵐ x ∂PR, LowerSemicontinuous (E x).toExtMetric.dist ∧
      FiniteGeodesics (D x).toExtMetric ∧ FiniteGeodesics (E x).toExtMetric ∧
      GermInverseHolder (D x).toExtMetric α ∧ GermInverseHolder (E x).toExtMetric α :=
    ae_of_all _ fun x => ⟨(E x).2.2, hregF _, hregF _, hregH _, hregH _⟩
  have hpd := comparison_of_profile_small_on_dense_blocks hd PR _ _ _ _ hα hα hgeom hdens
  refine ⟨fun _ => 1, fun _ _ => one_pos, ?_⟩
  refine profileDenseComparisonInput_of_comapEquiv _ _ _ _ _ (coordEquiv p.d) ?_
  refine profileDense_congr_ae ?_ ?_ hpd
  · filter_upwards [hae1] with x hx
    rw [hDeq x hx]
    rfl
  · filter_upwards [hae2] with x hx
    rw [hEeq x hx]
    rfl

end PositiveQMetric.S14

