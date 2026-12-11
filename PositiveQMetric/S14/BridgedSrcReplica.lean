import PositiveQMetric.S14.BridgedSrcBlocks
import PositiveQMetric.S15.BridgedNoiseKernel

/-!
# `I09SrcReplicaInput`: SV-14.18 on the conditional replicas of every source-model coupling

SV-15 round 4 (`S15/BridgedNoiseKernel.lean`) reduces interface I09 (Proposition 13.10, Theorem
1.2's field `enhancedFieldDetermination`) to `XferS11Inputs p` and `I09SrcReplicaInput p`:
SV-14.18's conclusion (`I09ReplicaDenseInput`) on the conditional-replica space of every
noise-keeping coupling of the source model (`S11.SrcCoupling`).

`i09ReplicaDenseInput_src` proves it on one coupling, with
* the white noise of the replica space read off the shared retained coordinates
  (`srcWc`, `exists_srcWhiteNoiseCoords`), a white noise under the law of the limiting noise;
* E-24's coarse field: the shared coarse correction at dyadic radii (`sharedCoarse`, an E-24
  coarse field by `coarseDec_increment_ae`), any E-24 version elsewhere;
* the two replicas regularized on a null set (measurable selector of good samples);
* fine-label independence in INDEP-1's array form (`replicaArrayBlocks`, from the complete
  blocks of `SrcCompleteBlocksInput`, INDEP-1 finding F9);
* SV-14.14's event bound only on rational annuli with dyadic radii (INDEP-1 finding F2);
* E-24's Lemma 2.9 consumer `e24_annularMixedDensityInput_arrays_rat` and SV-14.18's
  `comparison_of_profile_small_on_dense_blocks`.

`i09SrcReplicaInput_of_bridged` collects it over all couplings, and `i09_holds_src_bridged`
gives interface I09 through `S15.i09_holds_src`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly
open HigherDimLFPP (Rd)

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

theorem dyScale_split (g n : ℕ) :
    e24SplitScale (dyScale g) ⟨(1 / 2 : ℝ) ^ n, by positivity⟩ = dyScale (n + g) := by
  apply Subtype.ext
  change (1 / 2 : ℝ) ^ g * (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n + g)
  rw [pow_add, mul_comm]

theorem radIdx_pow (n : ℕ) : radIdx ((1 / 2 : ℝ) ^ n) = n :=
  radIdx_radius (d := 1) ((fun _ => 0), n)

/-- **SV-14.18 on the conditional replicas of a source-model coupling.** -/
theorem i09ReplicaDenseInput_src (hd : 3 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p)
    (hε : Tendsto ε atTop smallScales) (C : SrcCoupling p ε I2 I8) {g : ℕ}
    (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8)
    (hF9 : SrcCompleteBlocksInput C hε hg)
    (hgerm : S13.SV13_16Input C.P (i09CloseCode C))
    (hfull : FullMixedEventBoundOn RatDyadic
      (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.1))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.2)) (fun _ => 1)) :
    I09ReplicaDenseInput C := by
  classical
  have hne := i09_nonempty_space C
  have hN := C.measurable_noiseLim
  set PR := S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C) with hPR
  -- good samples and the measurable selector
  obtain ⟨α, hα, hgermae⟩ := germInverseHolder_of_SV13_16 C.P (i09CloseCode C) hgerm
  have hfacts := i09_close_facts H hε C
  let Good : Set (S11NSpace p.d I8.Core (srcModel p ε).J) := {s | I09LimitFacts (i09CloseCode C s) ∧
    GermInverseHolder ((i09CloseCode C s).toExtMetric.comapEquiv (coordEquiv p.d)) α}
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
    LSCMetric.toFin (i09CloseCode C (sel s))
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
  have hDeq : ∀ x, x.2.1 ∈ GM → D x = LSCMetric.toFin (i09CloseCode C x.2.1) := fun x hx => by
    change LSCMetric.toFin (i09CloseCode C (sel x.2.1)) = _
    rw [hselid _ hx]
  have hEeq : ∀ x, x.2.2 ∈ GM → E x = LSCMetric.toFin (i09CloseCode C x.2.2) := fun x hx => by
    change LSCMetric.toFin (i09CloseCode C (sel x.2.2)) = _
    rw [hselid _ hx]
  have hD : ∀ᵐ x ∂PR, D x = Dfin C x.2.1 := hae1.mono fun x hx => hDeq x hx
  have hE : ∀ᵐ x ∂PR, E x = Dfin C x.2.2 := hae2.mono fun x hx => hEeq x hx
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
    if ∃ n : ℕ, r = (1 / 2 : ℝ) ^ n then sharedCoarse g r x.1 y
    else if 0 < r then Gv r x y else 0
  have hGc : ∀ r x, Continuous (G r x) := by
    intro r x
    by_cases hdy : ∃ n : ℕ, r = (1 / 2 : ℝ) ^ n
    · simp only [G, hdy, ↓reduceIte]
      exact continuous_sharedCoarse g r x.1
    · by_cases hr : 0 < r
      · simp only [G, hdy, hr, ↓reduceIte]
        exact (hGv ⟨r, hr⟩).1 x
      · simp only [G, hdy, hr, ↓reduceIte]
        exact continuous_const
  have hGa : ∀ (a : RatAnnulus p.d) x, G a.radius x = sharedCoarse g a.radius x.1 := by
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
        exact continuous_sharedCoarse g r.1 x.1
      · simp only [G, hdy', ↓reduceIte]
        exact (measurable_sharedCoarse g r.1 y).comp measurable_fst
      · have h := coarseDec_increment_ae p.d (n + g) xx zz
        rw [← hfst] at h
        have h' := ae_of_ae_map measurable_fst.aemeasurable h
        have hr : r = ⟨(1 / 2 : ℝ) ^ n, by positivity⟩ := Subtype.ext hn
        subst hr
        have hdy2 : ∃ m : ℕ, (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ m := ⟨n, rfl⟩
        filter_upwards [h'] with x hx
        simp only [G, hdy2, ↓reduceIte, sharedCoarse, WR, radIdx_pow, dyScale_split]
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
  have hIB := replicaArrayBlocks C hε hg hgood hF9 D E hD hE G hGa hGD hGE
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

/-- The per-coupling inputs of `i09ReplicaDenseInput_src`. -/
def I09SrcCouplingInputs (p : Parameters) (g : ℕ) (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) :
    Prop :=
  ∀ (ε : ℕ → Scale) (hε : Tendsto ε atTop smallScales) (I2 : S11Prop112 p ε)
    (I8 : S11Prop82 p ε) (C : SrcCoupling p ε I2 I8),
    SrcCompleteBlocksInput C hε hg ∧ S13.SV13_16Input C.P (i09CloseCode C) ∧
      FullMixedEventBoundOn RatDyadic (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
        (fun x => LSCMetric.toFin (i09CloseCode C x.2.1))
        (fun x => LSCMetric.toFin (i09CloseCode C x.2.2)) (fun _ => 1)

/-- **`I09SrcReplicaInput`** (SV-15 round 4's replica input) from XFER-1's §§8, 10–11 bundle and
the per-coupling inputs. -/
theorem i09SrcReplicaInput_of_bridged (p : Parameters) [NeZero p.d] (H : XferS11Inputs p)
    {g : ℕ} (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) (hin : I09SrcCouplingInputs p g hg) :
    S15.I09SrcReplicaInput p := by
  intro ε hε I2 I8 C
  obtain ⟨hF9, hgerm, hfull⟩ := hin ε hε I2 I8 C
  exact i09ReplicaDenseInput_src p.dimension H hε C hg hF9 hgerm hfull

/-- **Interface I09** (`FieldDeterminationStatement`, Proposition 13.10) through SV-15 round 4. -/
theorem i09_holds_src_bridged (p : Parameters) [NeZero p.d] (H : XferS11Inputs p) {g : ℕ}
    (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) (hin : I09SrcCouplingInputs p g hg) :
    FieldDeterminationStatement p :=
  S15.i09_holds_src p H (i09SrcReplicaInput_of_bridged p H hg hin)

/-- The scale offset of INDEP-1's blocks exists. -/
theorem exists_src_offset (d : ℕ) : ∃ g : ℕ, srcR d * (1 / 2 : ℝ) ^ g ≤ 1 / 8 := by
  obtain ⟨g, hg⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 8 / srcR d by
    have := srcR_pos d; positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨g, ?_⟩
  have h := srcR_pos d
  rw [lt_div_iff₀ h] at hg
  linarith

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.i09ReplicaDenseInput_src
#print axioms PositiveQMetric.S14.i09SrcReplicaInput_of_bridged
#print axioms PositiveQMetric.S14.i09_holds_src_bridged
#print axioms PositiveQMetric.S14.exists_src_offset
