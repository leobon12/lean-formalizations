import PositiveQMetric.Bridges.IndepCanonical
import PositiveQMetric.Bridges.IndepGrid
import PositiveQMetric.Bridges.IndepIntrinsicSuperset
import PositiveQMetric.S12.WeightedTopology

/-!
# INDEP-1, repairs F1 + F2: the repaired fine-block input on rational annuli

* `FineBlockLimit`: the enhanced limit with retained fine blocks, in the form an extraction on
  any probability space supplies. Prelimit codes need not be functions of a white noise on the
  coupling space: it suffices that, at every large stage, codes of labels with pairwise disjoint
  footprints are independent (for example because their joint law is the white-noise model's,
  as in the noise-keeping extraction). `FineBlockLimit.iIndepFun` (SV-12.16 limit step) and
  `FineBlockLimit.ofCanonical` (every `CanonicalFineBlocks` is one).
* `RatAnnulus d = (Fin d → ℚ) × ℕ`: annuli with rational centers and dyadic radii `2^{-n}`, the
  countable family on which E-24's rational-grid lemma (`e24_every_point_rational_grid`) needs
  its labels (repair F2).
* `workingExhaustion`: the compact exhaustion `K_j` of the working annulus used by the intrinsic
  connectors (`workingExhaustion_subset`, `exists_workingExhaustion`).
* `IntrinsicBlocks P fineD fineE U δ`: **the single repaired named input**. One fine block per
  rational annulus with footprint `e24Footprint U δ z r` (`FineBlockLimit`), measurable decoding
  maps of the block code into local data with the regularity the measurability theorem needs, and
  the almost-sure identification of the decoded data with the true constrained fine metrics
  `fineD a ω`, `fineE a ω` of the annulus `a` (SV-12.13), on the test band and on `K_j`.
* `IntrinsicBlocks.iIndepSet`: intrinsic failure events of rational annuli with pairwise
  disjoint footprints are independent (with any null modifications), whatever the coefficients.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open HigherDimLFPP S14

/-! ### General enhanced block limits -/

/-- **Enhanced limit with retained fine blocks**, general form. -/
structure FineBlockLimit {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ι : Type*}
    (foot : ι → Set (Rd d)) where
  Yn : ℕ → ι → Ω → FineBlockCode
  Y : ι → Ω → FineBlockCode
  measurable_Yn : ∀ i, ∀ᶠ n in atTop, Measurable (Yn n i)
  measurable_Y : ∀ i, Measurable (Y i)
  tendsto : ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n => Yn n i ω) atTop (𝓝 (Y i ω))
  indep : ∀ (N : ℕ) (κ : Fin N → ι),
    Pairwise (fun j k => Disjoint (foot (κ j)) (foot (κ k))) →
    ∀ᶠ n in atTop, iIndepFun (fun j => Yn n (κ j)) P

namespace FineBlockLimit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*}
  {foot : ι → Set (Rd d)}

/-- **SV-12.16 limit step for general enhanced limits.** -/
theorem iIndepFun [IsProbabilityMeasure P] (B : FineBlockLimit P foot) {N : ℕ} (κ : Fin N → ι)
    (hdisj : Pairwise fun j k => Disjoint (foot (κ j)) (foot (κ k))) :
    ProbabilityTheory.iIndepFun (fun j => B.Y (κ j)) P := by
  have hev : ∀ᶠ n in atTop, (∀ j, Measurable (B.Yn n (κ j))) ∧
      ProbabilityTheory.iIndepFun (fun j => B.Yn n (κ j)) P :=
    (eventually_all.mpr fun j => B.measurable_Yn (κ j)).and (B.indep N κ hdisj)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  refine iIndepFun_of_ae_tendsto (Xn := fun n j => B.Yn (n + M) (κ j))
    (fun n j => (hM (n + M) (Nat.le_add_left M n)).1 j) (fun j => B.measurable_Y (κ j))
    (Eventually.of_forall fun n => (hM (n + M) (Nat.le_add_left M n)).2) fun j => ?_
  filter_upwards [B.tendsto (κ j)] with ω hω
  exact hω.comp (tendsto_add_atTop_nat M)

/-- Labels that are, up to null sets, universally measurable functions of their own limiting
block codes are independent on disjoint footprints. -/
theorem iIndepSet_of_uMeasurable [IsProbabilityMeasure P] (B : FineBlockLimit P foot)
    {N : ℕ} (κ : Fin N → ι) (hdisj : Pairwise fun j k => Disjoint (foot (κ j)) (foot (κ k)))
    (bad : Fin N → Set Ω) (S : Fin N → Set FineBlockCode)
    (hS : ∀ j, LQGMetric.UMeasurableSet (S j)) (hbad : ∀ j, bad j =ᵐ[P] B.Y (κ j) ⁻¹' S j) :
    ProbabilityTheory.iIndepSet bad P := by
  have hA : ∀ j, ∃ A : Set FineBlockCode, MeasurableSet A ∧
      B.Y (κ j) ⁻¹' S j =ᵐ[P] B.Y (κ j) ⁻¹' A := by
    intro j
    obtain ⟨A, hA, hpre, -⟩ :=
      S14.allArm_success_local_version P (B.Y (κ j)) (B.measurable_Y (κ j)) (hS j)
    exact ⟨A, hA, hpre⟩
  choose A hAm hAe using hA
  exact iIndepSet_of_ae_preimage (B.iIndepFun κ hdisj) bad A hAm
    fun j => (hbad j).trans (hAe j)

/-- Every white-noise-local `CanonicalFineBlocks` is a `FineBlockLimit`. -/
def ofCanonical {cut : ι → ℝ} (B : CanonicalFineBlocks P foot cut) : FineBlockLimit P foot where
  Yn := B.Yn
  Y := B.Y
  measurable_Yn := fun i => (B.noise_local i).mono fun _ h => measurable_of_noise_local h
  measurable_Y := B.measurable_Y
  tendsto := B.tendsto
  indep := fun N κ hdisj => by
    have hev : ∀ᶠ n in atTop, ∀ j, Measurable[HigherDimLQGMetric.wnsSigma P (B.W n)
        (foot (κ j)) (cut (κ j))] (B.Yn n (κ j)) :=
      eventually_all.mpr fun j => B.noise_local (κ j)
    exact hev.mono fun n hn => iIndepFun_of_noise_local (B.whiteNoise n)
      (fun j => foot (κ j)) hdisj (fun j => cut (κ j)) _ hn

end FineBlockLimit

/-! ### Rational annuli and the compact exhaustion -/

/-- Annuli with rational centers and dyadic radii `2^{-n}`: a countable family. -/
abbrev RatAnnulus (d : ℕ) : Type := (Fin d → ℚ) × ℕ

/-- The center of a rational annulus. -/
def RatAnnulus.center {d : ℕ} (a : RatAnnulus d) : Rd d := WithLp.toLp 2 fun i => (a.1 i : ℝ)

/-- The radius `2^{-n}` of a rational annulus. -/
def RatAnnulus.radius {d : ℕ} (a : RatAnnulus d) : Scale :=
  ⟨(1/2 : ℝ) ^ a.2, pow_pos (by norm_num) _⟩

theorem RatAnnulus.exists_of_ratCenter {d : ℕ} {z : Rd d} (hz : RatCenter z) (n : ℕ) :
    ∃ a : RatAnnulus d, a.center = z ∧ (a.radius : ℝ) = (1/2 : ℝ) ^ n := by
  choose q hq using hz
  refine ⟨(q, n), ?_, rfl⟩
  ext i
  simp [RatAnnulus.center, hq i]

/-- The compact exhaustion of the working annulus `{r/2 < ‖x - z‖ < 3r}`. -/
def workingExhaustion {d : ℕ} (z : Fin d → ℝ) (r : ℝ) (j : ℕ) : Set (Fin d → ℝ) :=
  {x | r / 2 + r / ((j : ℝ) + 3) ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 3 * r - r / ((j : ℝ) + 3)}

theorem workingExhaustion_subset {d : ℕ} (z : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    workingExhaustion z r j ⊆ workingAnnulus z r := by
  intro x hx
  have hpos : 0 < r / ((j : ℝ) + 3) := by positivity
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem exists_workingExhaustion {d : ℕ} (z : Fin d → ℝ) {r : ℝ} (_hr : 0 < r)
    (S : Set (Fin d → ℝ)) (hS : IsCompact S) (hSV : S ⊆ workingAnnulus z r) :
    ∃ j, S ⊆ workingExhaustion z r j := by
  rcases S.eq_empty_or_nonempty with he | hne
  · exact ⟨0, by rw [he]; exact empty_subset _⟩
  have hc : ContinuousOn (fun x : Fin d → ℝ => ‖x - z‖) S :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨xm, hxm, hmin⟩ := hS.exists_isMinOn hne hc
  obtain ⟨xM, hxM, hmax⟩ := hS.exists_isMaxOn hne hc
  have h1 : r / 2 < ‖xm - z‖ := (hSV hxm).1
  have h2 : ‖xM - z‖ < 3 * r := (hSV hxM).2
  set η := min (‖xm - z‖ - r / 2) (3 * r - ‖xM - z‖) with hη
  have hηpos : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨j, hj⟩ := exists_nat_gt (r / η)
  refine ⟨j, fun x hx => ?_⟩
  have hjr : r / ((j : ℝ) + 3) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hηpos] at hj
    nlinarith
  have hxmin : ‖xm - z‖ ≤ ‖x - z‖ := hmin hx
  have hxmax : ‖x - z‖ ≤ ‖xM - z‖ := hmax hx
  have hη1 : η ≤ ‖xm - z‖ - r / 2 := min_le_left _ _
  have hη2 : η ≤ 3 * r - ‖xM - z‖ := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

/-! ### The repaired named input -/

/-- **The repaired named input (producers SV-11.2 noise-keeping extraction, SV-12.13
identification, A.2 / SV-14.16 code regularity).** For the fine metrics `fineD a ω`, `fineE a ω`
of the rational annuli `a` (`e^{-ξ G}·D`, `e^{-ξ G}·E` with the coarse field `G` deleted at the
annulus' scale, possibly anchored at its center), on the countable family of rational annuli:

* `blocks`: one fine block per rational annulus, with footprint `e24Footprint U δ z r`;
* `dA`, `eA`, `eK`: measurable decodings of the block code into local data (lower semicontinuous
  constrained arm metrics; continuous approximants increasing to the constrained connector
  metrics);
* `ident`: almost surely the decoded data are the true constrained metrics of the fine pair: on
  the closed test band for the arms and on the compact exhaustion `workingExhaustion` for the
  connectors. -/
structure IntrinsicBlocks {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (fineD fineE : RatAnnulus d → Ω → ExtMetric (Fin d → ℝ)) (U : Set (Rd d)) (δ : ℝ) where
  blocks : FineBlockLimit P (fun a : RatAnnulus d => e24Footprint U δ a.center a.radius)
  dA : RatAnnulus d → FineBlockCode → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞
  eA : RatAnnulus d → FineBlockCode → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞
  eK : RatAnnulus d → FineBlockCode → ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞
  dA_lsc : ∀ a c, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => dA a c xy.1 xy.2)
  dA_meas : ∀ a, Measurable (fun p : FineBlockCode × ((Fin d → ℝ) × (Fin d → ℝ)) =>
    dA a p.1 p.2.1 p.2.2)
  eA_lsc : ∀ a c, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => eA a c xy.1 xy.2)
  eA_meas : ∀ a, Measurable (fun p : FineBlockCode × ((Fin d → ℝ) × (Fin d → ℝ)) =>
    eA a p.1 p.2.1 p.2.2)
  eK_cont : ∀ a c j n, Continuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => eK a c j n xy.1 xy.2)
  eK_meas : ∀ a j n, Measurable (fun p : FineBlockCode × ((Fin d → ℝ) × (Fin d → ℝ)) =>
    eK a p.1 j n p.2.1 p.2.2)
  eK_mono : ∀ a c j x y, Monotone (fun n => eK a c j n x y)
  ident : ∀ a : RatAnnulus d, ∀ᵐ ω ∂P,
    (∀ x y, dA a (blocks.Y a ω) x y = internalEDist ((fineD a ω).pt ''
      testBand (WithLp.ofLp a.center) a.radius) ((fineD a ω).pt x)
        ((fineD a ω).pt y)) ∧
    (∀ x y, eA a (blocks.Y a ω) x y = internalEDist ((fineE a ω).pt ''
      testBand (WithLp.ofLp a.center) a.radius) ((fineE a ω).pt x)
        ((fineE a ω).pt y)) ∧
    (∀ j x y, eKlim (eK a (blocks.Y a ω)) j x y = internalEDist ((fineE a ω).pt ''
      workingExhaustion (WithLp.ofLp a.center) a.radius j) ((fineE a ω).pt x)
        ((fineE a ω).pt y))

namespace IntrinsicBlocks

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {fineD fineE : RatAnnulus d → Ω → ExtMetric (Fin d → ℝ)} {U : Set (Rd d)} {δ : ℝ}

/-- The identification event of one annulus. -/
def Ident (I : IntrinsicBlocks P fineD fineE U δ) (a : RatAnnulus d) (ω : Ω) : Prop :=
  (∀ x y, I.dA a (I.blocks.Y a ω) x y = internalEDist ((fineD a ω).pt ''
      testBand (WithLp.ofLp a.center) a.radius) ((fineD a ω).pt x)
        ((fineD a ω).pt y)) ∧
    (∀ x y, I.eA a (I.blocks.Y a ω) x y = internalEDist ((fineE a ω).pt ''
      testBand (WithLp.ofLp a.center) a.radius) ((fineE a ω).pt x)
        ((fineE a ω).pt y)) ∧
    (∀ j x y, eKlim (I.eK a (I.blocks.Y a ω)) j x y = internalEDist ((fineE a ω).pt ''
      workingExhaustion (WithLp.ofLp a.center) a.radius j) ((fineE a ω).pt x)
        ((fineE a ω).pt y))

/-- The intrinsic failure event of a rational annulus, together with the null event where the
identification fails. -/
def bad (I : IntrinsicBlocks P fineD fineE U δ) (ε A C : ℝ) (a : RatAnnulus d) : Set Ω :=
  {ω | ¬ IntrinsicSuccess (I.dA a (I.blocks.Y a ω)) (I.eA a (I.blocks.Y a ω))
      (I.eK a (I.blocks.Y a ω)) ε A C (WithLp.ofLp a.center) a.radius} ∪
    {ω | ¬ I.Ident a ω}

theorem ae_ident (I : IntrinsicBlocks P fineD fineE U δ) (a : RatAnnulus d) :
    ∀ᵐ ω ∂P, I.Ident a ω := I.ident a

/-- **Independence of intrinsic fine labels on disjoint footprints** (the coefficients may
depend on the annulus). -/
theorem iIndepSet_bad [IsProbabilityMeasure P] (I : IntrinsicBlocks P fineD fineE U δ)
    (ε A C : RatAnnulus d → ℝ) {N : ℕ} (κ : Fin N → RatAnnulus d)
    (hdisj : Pairwise fun j k => Disjoint (e24Footprint U δ (κ j).center (κ j).radius)
      (e24Footprint U δ (κ k).center (κ k).radius)) :
    ProbabilityTheory.iIndepSet (fun j => I.bad (ε (κ j)) (A (κ j)) (C (κ j)) (κ j)) P := by
  refine I.blocks.iIndepSet_of_uMeasurable κ hdisj _
    (fun j => {c | ¬ IntrinsicSuccess (I.dA (κ j) c) (I.eA (κ j) c) (I.eK (κ j) c)
      (ε (κ j)) (A (κ j)) (C (κ j)) (WithLp.ofLp (κ j).center) (κ j).radius})
    (fun j => uMeasurableSet_intrinsicFailure (I.dA (κ j)) (I.eA (κ j)) (I.eK (κ j))
      (I.dA_lsc (κ j)) (I.dA_meas (κ j)) (I.eA_lsc (κ j)) (I.eA_meas (κ j))
      (I.eK_cont (κ j)) (I.eK_meas (κ j)) (I.eK_mono (κ j)) _ _ _ _ _) fun j => ?_
  have hnull : {ω | ¬ I.Ident (κ j) ω} =ᵐ[P] (∅ : Set Ω) := by
    rw [ae_eq_empty]
    exact measure_mono_null (fun ω hω => hω) (ae_iff.mp (I.ae_ident (κ j)))
  unfold IntrinsicBlocks.bad
  refine (EventuallyEqSet.union EventuallyEq.rfl hnull).trans ?_
  rw [union_empty]
  exact EventuallyEq.rfl

end IntrinsicBlocks

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.FineBlockLimit.iIndepFun
#print axioms PositiveQMetric.Bridges.FineBlockLimit.iIndepSet_of_uMeasurable
#print axioms PositiveQMetric.Bridges.exists_workingExhaustion
#print axioms PositiveQMetric.Bridges.IntrinsicBlocks.iIndepSet_bad
