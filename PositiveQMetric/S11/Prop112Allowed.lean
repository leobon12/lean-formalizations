import PositiveQMetric.S11.LFPPFieldFacts

/-!
# Proposition 11.2 in S11's form with *allowed* cutoffs only

`S11Prop112 p ε` (round 2) asks for an E-24 label system (Lemma 2.9's hypotheses) whose `full`
labels are the S11 success bits at **every** pair (cutoff index `n`, dyadic scale `m`):
`cut : ℕ → ∀ m, labels.Cutoff (scale m)` and `full_eq` for all `n, m`.

**Finding (specification).** Lemma 2.9's label systems are only required, and only constructible,
at *allowed* cutoffs. E-24's `Cutoff r` is "the family of allowed cutoffs at radius `r`, so no
small-failure bound is requested at unallowed mollifications".
* At a pair with `ε_n ≫ 2^{-m}` (cutoff coarser than the annulus), the prelimit metric on the
  annular band is driven by the fine field (scales `< γ 2^{-m}`) *mollified at scale `ε_n`*. That
  depends on fine noise at distance `≈ R_ρ ε_n ≫ δ 2^{-m}` from the band, i.e. outside the
  E-24 footprint.
* `permitted` (fine-block locality, for every family of disjoint footprints) forces the bad labels
  to be footprint-local. `transfer` and `full_eq` force the success bits, hence S11's attachment and
  connector events for `prelimitMetric (ε n)`, on `¬bad ∩ {coarse oscillation ≤ M}` for every `M`.
* A local bad label cannot see the nonlocal fine noise that can spoil those events.

So the all-pairs form cannot be produced by the paper's construction (Proposition 11.2 +
Lemma 2.9). I have not formalized the impossibility; it would need a positivity statement for
nonlocal Gaussian fluctuations.

**What S11 actually uses.** The label system enters S11 only through `prop112_block`, i.e. the
block-failure estimate `S11AnnularBlockInput`, which is required only *eventually in `n`* for each
fixed family of scales.

**Corrected form.** `S11Prop112A p ε` is the same as `S11Prop112` except that the label cutoffs
and `full_eq` are required only from an index `nmin m` on (the allowed cutoffs at radius `2^{-m}`).
* `S11Prop112.toA`: the old form gives the new one.
* `prop112A_block`: the new form gives S11's block input, exactly as `prop112_block` does for the
  old form.
* `S11Prop112Core`, `S11Prop112.toCore`, `S11Prop112A.toCore`: the data S11's pipeline uses
  (template, bits, menus, constants, events, block input); both forms produce it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly

variable {p : Parameters} {ε : ℕ → Scale}

/-- **Proposition 11.2 with allowed cutoffs** (corrected form of `S11Prop112`): the label cutoffs
and the identification of the `full` labels with the success bits are required only for
`n ≥ nmin m`. -/
structure S11Prop112A (p : Parameters) (ε : ℕ → Scale) where
  a1 : {r : ℚ // 0 < r}
  a0 : {r : ℚ // 0 < r}
  b0 : {r : ℚ // 0 < r}
  b1 : {r : ℚ // 0 < r}
  lt10 : a1.1 < a0.1
  lt00 : a0.1 < b0.1
  lt01 : b0.1 < b1.1
  Θ : Type
  bit : Θ → ℝ → ℕ → (Fin p.d → ℚ) → ℕ → Distribution p.d → Bool
  measurable_bit : ∀ θ M n z m, Measurable (bit θ M n z m)
  menu : (Fin p.d → ℚ) → ℕ → Finset (Fin p.d → ℚ)
  menuSize : ℕ
  menu_card : ∀ z m, (menu z m).card ≤ menuSize
  menuRadius : ℝ
  menu_close : ∀ z m, ∀ v ∈ menu z m,
    dist (HigherDimLFPP.ratPt v) (HigherDimLFPP.ratPt z) ≤ menuRadius * (1 / 2 : ℝ) ^ m
  C0 : Θ → ℝ → ℝ≥0
  events : ∀ θ M n z m (h : Distribution p.d), bit θ M n z m h = true →
    S11PrelimitAttachmentEvent (contExtMetric (prelimitMetric p (ε n) h))
        (s11AnnularInner a0 (s11DyadicAnnulus z m)) (s11AnnularOuter b0 (s11DyadicAnnulus z m))
        (B_band (s11AnnularInner a1 (s11DyadicAnnulus z m))
          (s11AnnularOuter b1 (s11DyadicAnnulus z m))) (menu z m) (C0 θ M) ∧
      S11PrelimitConnectorEvent (contExtMetric (prelimitMetric p (ε n) h))
        (s11AnnularInner a0 (s11DyadicAnnulus z m)) (s11AnnularOuter b0 (s11DyadicAnnulus z m))
        (B_band (s11AnnularInner a1 (s11DyadicAnnulus z m))
          (s11AnnularOuter b1 (s11DyadicAnnulus z m))) (C0 θ M)
  ΩW : Type
  mΩW : MeasurableSpace ΩW
  PW : Measure ΩW
  probW : IsProbabilityMeasure PW
  W : HigherDimLFPP.WN p.d → ΩW → ℝ
  whiteNoise : HigherDimLFPP.IsWhiteNoise PW W
  kernel : NoiseKernel p.d
  γ : Scale
  R : ℝ
  la : ℝ
  lb : ℝ
  δ : ℝ
  hR : 0 ≤ R
  hla : 0 < la
  hlab : la < lb
  hδ : 0 ≤ δ
  hδsmall : δ < la / 8
  U : Set (HigherDimLFPP.Rd p.d)
  hU : ∀ u ∈ U, la < ‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖ < lb
  labels : E24LabelSystem (Θ := Θ) PW W kernel γ R U δ
  scale : ℕ → Scale
  hscale : ∀ m, (scale m).1 = (1 / 2 : ℝ) ^ m
  /-- The first allowed cutoff index at radius `2^{-m}`. -/
  nmin : ℕ → ℕ
  cut : ∀ m n, nmin m ≤ n → labels.Cutoff (scale m)
  field : ΩW → Distribution p.d
  measurable_field : Measurable field
  field_law : PW.map field = fieldLaw p
  full_eq : ∀ θ M m n (hn : nmin m ≤ n) z,
    labels.full θ M (scale m) (cut m n hn) (HigherDimLFPP.ratPt z) =
      field ⁻¹' {h | bit θ M n z m h = true}

attribute [instance] S11Prop112A.mΩW S11Prop112A.probW

/-- The all-pairs form gives the allowed-cutoff form (`nmin = 0`). -/
def S11Prop112.toA (I2 : S11Prop112 p ε) : S11Prop112A p ε where
  a1 := I2.a1
  a0 := I2.a0
  b0 := I2.b0
  b1 := I2.b1
  lt10 := I2.lt10
  lt00 := I2.lt00
  lt01 := I2.lt01
  Θ := I2.Θ
  bit := I2.bit
  measurable_bit := I2.measurable_bit
  menu := I2.menu
  menuSize := I2.menuSize
  menu_card := I2.menu_card
  menuRadius := I2.menuRadius
  menu_close := I2.menu_close
  C0 := I2.C0
  events := I2.events
  ΩW := I2.ΩW
  mΩW := I2.mΩW
  PW := I2.PW
  probW := I2.probW
  W := I2.W
  whiteNoise := I2.whiteNoise
  kernel := I2.kernel
  γ := I2.γ
  R := I2.R
  la := I2.la
  lb := I2.lb
  δ := I2.δ
  hR := I2.hR
  hla := I2.hla
  hlab := I2.hlab
  hδ := I2.hδ
  hδsmall := I2.hδsmall
  U := I2.U
  hU := I2.hU
  labels := I2.labels
  scale := I2.scale
  hscale := I2.hscale
  nmin := fun _ => 0
  cut := fun m n _ => I2.cut n m
  field := I2.field
  measurable_field := I2.measurable_field
  field_law := I2.field_law
  full_eq := fun θ M m n _ z => I2.full_eq θ M n z m

open Classical in
/-- SV-11.3's block input from Lemma 2.9 along an allowed-cutoff schedule: the block-failure
estimate holds for every `n` beyond the allowed thresholds of the scales involved. -/
theorem s11_annularBlockInput_of_labelSystem_allowed {d : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R a b δ : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hab : a < b) (hδ : 0 ≤ δ) (hsmall : δ < a / 8)
    (U : Set (Rd d)) (hU : ∀ u ∈ U, a < ‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖ < b)
    (E : E24LabelSystem (Θ := Θ) P W K γ R U δ)
    (scale : ℕ → Scale) (hscale : ∀ m, (scale m).1 = (1 / 2 : ℝ) ^ m)
    (nmin : ℕ → ℕ) (cut : ∀ m n, nmin m ≤ n → E.Cutoff (scale m)) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ θ : ℕ → Θ, ∃ M : ℕ → ℝ,
      ∀ B : ℝ, 0 ≤ B → ∃ C0 : ℕ,
        ∀ (z : Fin d → ℚ) (N : ℕ) (m : Fin N → ℕ),
          (∀ i j, i < j → m i + L ≤ m j) →
          ∀ n (hn : ∀ i, nmin (m i) ≤ n),
            P {ω | (((Finset.univ.filter (fun i =>
                ω ∈ E.full (θ C0) (M C0) (scale (m i)) (cut (m i) n (hn i))
                  (HigherDimLFPP.ratPt z))).card : ℕ) : ℝ) < (N : ℝ) / 2} ≤
              ENNReal.ofReal (2 * Real.exp (-B * N)) := by
  classical
  obtain ⟨κ, hκ, -, L, hL, hB⟩ := e24_annular_density_from_fine_blocks P W hW K γ hR ha hab
    hδ hsmall U hU E
  choose θ M _ hbound using fun k : ℕ => hB (k : ℝ)
  refine ⟨L, hL, θ, M, fun B _ => ⟨⌈B⌉₊, fun z N m hm n hn => ?_⟩⟩
  have hgap : ∀ i j : Fin N, i < j →
      (scale (m j)).1 ≤ (1 / 2 : ℝ) ^ L * (scale (m i)).1 := by
    intro i j hij
    rw [hscale, hscale, ← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hm i j hij; omega)
  have hclose : ∀ i : Fin N, ‖WithLp.ofLp (HigherDimLFPP.ratPt z - HigherDimLFPP.ratPt z)‖ ≤
      κ * (scale (m i)).1 := fun i => by
    rw [sub_self]
    simp only [WithLp.ofLp_zero, norm_zero]
    exact mul_nonneg hκ.le (scale (m i)).2.le
  have h := (hbound ⌈B⌉₊ (fun i => scale (m i)) (fun _ => HigherDimLFPP.ratPt z)
    (fun i => cut (m i) n (hn i)) (HigherDimLFPP.ratPt z) hgap hclose).2
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hBc : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
  gcongr

/-- **The allowed-cutoff form gives S11's block input** (as `prop112_block` for the old form). -/
theorem prop112A_block (I2 : S11Prop112A p ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ θ : ℕ → I2.Θ, ∃ M : ℕ → ℝ,
      S11AnnularBlockInput (fieldLaw p) L
        (fun k n z m h => I2.bit (θ k) (M k) n z m h) := by
  classical
  obtain ⟨L, hL, θ, M, hblock⟩ := s11_annularBlockInput_of_labelSystem_allowed I2.PW I2.W
    I2.whiteNoise I2.kernel I2.γ I2.hR I2.hla I2.hlab I2.hδ I2.hδsmall I2.U I2.hU I2.labels
    I2.scale I2.hscale I2.nmin I2.cut
  refine ⟨L, hL, θ, M, fun B hB => ?_⟩
  obtain ⟨C0, hC0⟩ := hblock B hB
  refine ⟨C0, fun z N m hm => ?_⟩
  have hev : ∀ᶠ n in atTop, ∀ i, I2.nmin (m i) ≤ n := by
    rw [eventually_all]
    exact fun i => eventually_ge_atTop _
  filter_upwards [hev] with n hn
  let g : Distribution p.d → (Fin N → Bool) := fun h i => I2.bit (θ C0) (M C0) n z (m i) h
  have hg : Measurable g := measurable_pi_iff.mpr fun i => I2.measurable_bit _ _ _ _ _
  let T : Set (Fin N → Bool) :=
    {b | (((Finset.univ.filter (fun i => b i = true)).card : ℕ) : ℝ) < (N : ℝ) / 2}
  have hS : MeasurableSet (g ⁻¹' T) := hg (Set.to_countable T).measurableSet
  have hset : I2.field ⁻¹' (g ⁻¹' T) =
      {ω | (((Finset.univ.filter (fun i =>
        ω ∈ I2.labels.full (θ C0) (M C0) (I2.scale (m i)) (I2.cut (m i) n (hn i))
          (HigherDimLFPP.ratPt z))).card : ℕ) : ℝ) < (N : ℝ) / 2} := by
    ext ω
    simp only [mem_preimage, Set.mem_ofPred_eq, T, g, I2.full_eq]
  have hlaw := measure_preimage_of_map I2.measurable_field I2.field_law hS
  change fieldLaw p (g ⁻¹' T) ≤ _
  rw [← hlaw, hset]
  exact hC0 z N m hm n hn

/-- The data of Proposition 11.2 that S11's pipeline uses: the annular template, the success
bits with their events, the deterministic menus and constants, and the block-failure input. -/
structure S11Prop112Core (p : Parameters) (ε : ℕ → Scale) where
  a1 : {r : ℚ // 0 < r}
  a0 : {r : ℚ // 0 < r}
  b0 : {r : ℚ // 0 < r}
  b1 : {r : ℚ // 0 < r}
  lt10 : a1.1 < a0.1
  lt00 : a0.1 < b0.1
  lt01 : b0.1 < b1.1
  Θ : Type
  bit : Θ → ℝ → ℕ → (Fin p.d → ℚ) → ℕ → Distribution p.d → Bool
  measurable_bit : ∀ θ M n z m, Measurable (bit θ M n z m)
  menu : (Fin p.d → ℚ) → ℕ → Finset (Fin p.d → ℚ)
  menuSize : ℕ
  menu_card : ∀ z m, (menu z m).card ≤ menuSize
  menuRadius : ℝ
  menu_close : ∀ z m, ∀ v ∈ menu z m,
    dist (HigherDimLFPP.ratPt v) (HigherDimLFPP.ratPt z) ≤ menuRadius * (1 / 2 : ℝ) ^ m
  C0 : Θ → ℝ → ℝ≥0
  events : ∀ θ M n z m (h : Distribution p.d), bit θ M n z m h = true →
    S11PrelimitAttachmentEvent (contExtMetric (prelimitMetric p (ε n) h))
        (s11AnnularInner a0 (s11DyadicAnnulus z m)) (s11AnnularOuter b0 (s11DyadicAnnulus z m))
        (B_band (s11AnnularInner a1 (s11DyadicAnnulus z m))
          (s11AnnularOuter b1 (s11DyadicAnnulus z m))) (menu z m) (C0 θ M) ∧
      S11PrelimitConnectorEvent (contExtMetric (prelimitMetric p (ε n) h))
        (s11AnnularInner a0 (s11DyadicAnnulus z m)) (s11AnnularOuter b0 (s11DyadicAnnulus z m))
        (B_band (s11AnnularInner a1 (s11DyadicAnnulus z m))
          (s11AnnularOuter b1 (s11DyadicAnnulus z m))) (C0 θ M)
  block : ∃ L : ℕ, 1 ≤ L ∧ ∃ θ : ℕ → Θ, ∃ M : ℕ → ℝ,
    S11AnnularBlockInput (fieldLaw p) L (fun k n z m h => bit (θ k) (M k) n z m h)

/-- The allowed-cutoff form gives the core data. -/
def S11Prop112A.toCore (I2 : S11Prop112A p ε) : S11Prop112Core p ε :=
  ⟨I2.a1, I2.a0, I2.b0, I2.b1, I2.lt10, I2.lt00, I2.lt01, I2.Θ, I2.bit, I2.measurable_bit,
    I2.menu, I2.menuSize, I2.menu_card, I2.menuRadius, I2.menu_close, I2.C0, I2.events,
    prop112A_block I2⟩

/-- The all-pairs form gives the core data. -/
def S11Prop112.toCore (I2 : S11Prop112 p ε) : S11Prop112Core p ε := I2.toA.toCore

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s11_annularBlockInput_of_labelSystem_allowed
#print axioms PositiveQMetric.S11.prop112A_block
