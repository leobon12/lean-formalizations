import PositiveQMetric.S11.E24SourceUnit

/-!
# `S11Prop112A` along every cutoff sequence from one cutoff-free unit-scale input

Packet PR-SV-11 round 8 (ruling Q27). Round 7 built `S11Prop112A p ε` on the source model for one
cutoff sequence `ε` from per-sequence data (`S11SrcProp112UnitInput p ε`). Here the input carries
no cutoff sequence. `S11UnitProp112 p` holds:

* the template: radii, menus, the base labels `Θ₀` with constants `C0`, the split factor `γ`;
* an allowed cutoff ratio `s₀ > 0`;
* Proposition 11.2 for the unit-scale fine field below `γ`, uniformly over cutoffs `s ≤ s₀`
  (`unit_small`);
* measurability of S11's event sets at every cutoff (`measurable_events`);
* Lemma 2.9's locality for the fine-failure sets at allowed cutoffs `s ≤ s₀ 2^{-m}`
  (`permitted`).

For every cutoff sequence `ε → 0`, `S11UnitProp112.toUnitInput` builds the per-sequence input:
the first allowed index `nmin m` is chosen so that `ε_n ≤ s₀ 2^{-m}` for all `n ≥ nmin m`. So
`s11Prop112A_of_unit : S11UnitProp112 p → ∀ ε → 0, Nonempty (S11Prop112A p ε)` is the field `I2`
of `XferS11InputsA` and the field `prop112` of `Theorem12OpenInputs5A`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

namespace PositiveQMetric.S11

open Assembly

/-- **Proposition 11.2 at unit scale, cutoff-free** (with the measurability and locality that
Lemma 2.9 asks of the fine-failure labels). -/
structure S11UnitProp112 (p : Parameters) where
  a1 : {r : ℚ // 0 < r}
  a0 : {r : ℚ // 0 < r}
  b0 : {r : ℚ // 0 < r}
  b1 : {r : ℚ // 0 < r}
  lt10 : a1.1 < a0.1
  lt00 : a0.1 < b0.1
  lt01 : b0.1 < b1.1
  menu : (Fin p.d → ℚ) → ℕ → Finset (Fin p.d → ℚ)
  Θ₀ : Type
  C0 : Θ₀ → ℝ≥0
  /-- Lemma 2.9's split factor `γ` (split scale `γ r`). -/
  γ : Scale
  /-- The allowed cutoff ratio: cutoffs `s ≤ s₀ r` at radius `r`. -/
  s₀ : ℝ
  hs₀ : 0 < s₀
  menuSize : ℕ
  menu_card : ∀ z m, (menu z m).card ≤ menuSize
  menuRadius : ℝ
  menu_close : ∀ z m, ∀ v ∈ menu z m,
    dist (ratPt v) (ratPt z) ≤ menuRadius * (1 / 2 : ℝ) ^ m
  /-- Covariant menus: the menu at `(q, m)` contains the scaled, translated unit menu. -/
  menu_covariant : ∀ q m, ∀ v ∈ menu 0 0, ∃ w ∈ menu q m,
    (dyScale m).1 • ratPt v + ratPt q = ratPt w
  la : ℝ
  lb : ℝ
  δ : ℝ
  hla : 0 < la
  hlab : la < lb
  hδ : 0 ≤ δ
  hδsmall : δ < la / 8
  U : Set (Rd p.d)
  hU : ∀ u ∈ U, la < ‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖ < lb
  /-- Named input: S11's event sets at every cutoff are measurable sets of distributions. -/
  measurable_events : ∀ (s : Scale) (m : ℕ) (q : Fin p.d → ℚ) (C : ℝ≥0),
    MeasurableSet {h : Distribution p.d | S11EventsAt p s h
      (s11AnnularInner a0 (s11DyadicAnnulus q m)) (s11AnnularOuter b0 (s11DyadicAnnulus q m))
      (B_band (s11AnnularInner a1 (s11DyadicAnnulus q m))
        (s11AnnularOuter b1 (s11DyadicAnnulus q m))) (menu q m) C}
  /-- Named input: **Proposition 11.2 at unit scale** for the fine field below `γ`, uniformly
  over the cutoffs `s ≤ s₀`. -/
  unit_small : ∀ qq : ℝ, 0 < qq → ∃ θ : Θ₀, ∀ s : Scale, s.1 ≤ s₀ →
    srcP.real {ω | srcFineAt p.d γ ω ∉ {h : Distribution p.d | S11EventsAt p s h
      (s11AnnularInner a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))) (menu 0 0) (C0 θ)}} ≤ qq
  /-- Named input: **Lemma 2.9's locality** of the fine-failure labels at allowed cutoffs. A
  label is given by a radius `r`, a centre `z` and an optional cutoff `o` (`none`: the empty
  label). At a template pair `(r, z) = (2^{-m}, q)` with an allowed cutoff `s ≤ s₀ 2^{-m}`, the
  label is the failure of S11's events at cutoff `s` for the fine field below `γ 2^{-m}`, with
  the constant `e^{2ξθ₂} C0(θ₁)`; otherwise it is empty. -/
  permitted : ∀ (θ : Θ₀ × ℕ) {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd p.d)
    (o : Fin N → Option Scale),
    (∀ i s, o i = some s → ∀ m q, srcDecode (r i) (z i) = some (m, q) →
      s.1 ≤ s₀ * (dyScale m).1) →
    Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i))
      (e24Footprint U δ (z j) (r j))) →
    E24PermittedLabels srcP (srcW p.d) (fun i => e24Footprint U δ (z i) (r i))
      (fun i => e24SplitScale γ (r i))
      (fun i => match o i, srcDecode (r i) (z i) with
        | some s, some (m, q) =>
          {ω | srcFineAt p.d (e24SplitScale γ (dyScale m)) ω ∉
            {h : Distribution p.d | S11EventsAt p s h
              (s11AnnularInner a0 (s11DyadicAnnulus q m))
              (s11AnnularOuter b0 (s11DyadicAnnulus q m))
              (B_band (s11AnnularInner a1 (s11DyadicAnnulus q m))
                (s11AnnularOuter b1 (s11DyadicAnnulus q m))) (menu q m)
              (Real.toNNReal (Real.exp (p.ξ.1 * (2 * (θ.2 : ℝ)))) * C0 θ.1)}}
        | _, _ => ∅)

namespace S11UnitProp112

variable {p : Parameters} (U : S11UnitProp112 p)

/-- Along a cutoff sequence `ε → 0`, eventually `ε_n ≤ s₀ 2^{-m}`. -/
theorem eventually_allowed {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) (m : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n → (ε n).1 ≤ U.s₀ * (dyScale m).1 := by
  have h0 : Tendsto (fun n => (ε n).1) atTop (𝓝 (0 : ℝ)) := by
    have := hε
    rw [smallScales, tendsto_comap_iff] at this
    exact this
  have hpos : 0 < U.s₀ * (dyScale m).1 := mul_pos U.hs₀ (dyScale m).2
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h0).2 _ hpos)
  exact ⟨N, fun n hn => (hN n hn).le⟩

/-- The first allowed cutoff index at radius `2^{-m}`. -/
def nminOf {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) (m : ℕ) : ℕ :=
  (U.eventually_allowed hε m).choose

theorem nminOf_spec {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) (m n : ℕ)
    (hn : U.nminOf hε m ≤ n) : (ε n).1 ≤ U.s₀ * (dyScale m).1 :=
  (U.eventually_allowed hε m).choose_spec n hn

/-- The template along `ε`. -/
def toT {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) : S11SrcTemplate p ε where
  a1 := U.a1
  a0 := U.a0
  b0 := U.b0
  b1 := U.b1
  lt10 := U.lt10
  lt00 := U.lt00
  lt01 := U.lt01
  menu := U.menu
  Θ₀ := U.Θ₀
  C0 := U.C0
  nmin := U.nminOf hε
  γ := U.γ

/-- The optional cutoff of a label of the template along `ε`. -/
def sel {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) (r : Scale) (n : ℕ) (z : Rd p.d) :
    Option Scale :=
  match srcDecode r z with
  | some (m, _) => if U.nminOf hε m ≤ n then some (ε n) else none
  | none => none

theorem sel_allowed {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) (r : Scale) (n : ℕ)
    (z : Rd p.d) (s : Scale) (hs : U.sel hε r n z = some s) (m : ℕ) (q : Fin p.d → ℚ)
    (hd : srcDecode r z = some (m, q)) : s.1 ≤ U.s₀ * (dyScale m).1 := by
  unfold sel at hs
  rw [hd] at hs
  simp only at hs
  split_ifs at hs with hn
  rw [Option.some_inj] at hs
  rw [← hs]
  exact U.nminOf_spec hε m n hn

/-- The template's bad labels are the cutoff-free labels at the selected cutoff. -/
theorem bad_eq {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) (θ : U.Θ₀ × ℕ) (r : Scale)
    (n : ℕ) (z : Rd p.d) :
    (U.toT hε).bad θ r n z =
      (match U.sel hε r n z, srcDecode r z with
        | some s, some (m, q) =>
          {ω | srcFineAt p.d (e24SplitScale U.γ (dyScale m)) ω ∉
            {h : Distribution p.d | S11EventsAt p s h
              (s11AnnularInner U.a0 (s11DyadicAnnulus q m))
              (s11AnnularOuter U.b0 (s11DyadicAnnulus q m))
              (B_band (s11AnnularInner U.a1 (s11DyadicAnnulus q m))
                (s11AnnularOuter U.b1 (s11DyadicAnnulus q m))) (U.menu q m)
              (Real.toNNReal (Real.exp (p.ξ.1 * (2 * (θ.2 : ℝ)))) * U.C0 θ.1)}}
        | _, _ => (∅ : Set SrcΩ)) := by
  unfold S11SrcTemplate.bad sel
  rcases hd : srcDecode r z with _ | ⟨m, q⟩
  · rfl
  · by_cases hn : U.nminOf hε m ≤ n
    · have hn' : (U.toT hε).nmin m ≤ n := hn
      simp only [hn, hn', ↓reduceIte]
      rfl
    · have hn' : ¬ (U.toT hε).nmin m ≤ n := hn
      simp only [hn, hn', ↓reduceIte]

/-- The per-sequence data along `ε`. -/
def toData {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) : S11SrcProp112Data p ε where
  T := U.toT hε
  menuSize := U.menuSize
  menu_card := U.menu_card
  menuRadius := U.menuRadius
  menu_close := U.menu_close
  measurable_events := fun n m z C => U.measurable_events (ε n) m z C
  la := U.la
  lb := U.lb
  δ := U.δ
  hla := U.hla
  hlab := U.hlab
  hδ := U.hδ
  hδsmall := U.hδsmall
  U := U.U
  hU := U.hU
  permitted := fun θ N r z η hdisj _ => by
    have h := U.permitted θ r z (fun i => U.sel hε (r i) (η i) (z i))
      (fun i s hs m q hd => U.sel_allowed hε (r i) (η i) (z i) s hs m q hd) hdisj
    have he : (fun i => (U.toT hε).bad θ (r i) (η i) (z i)) =
        fun i => (match U.sel hε (r i) (η i) (z i), srcDecode (r i) (z i) with
          | some s, some (m, q) =>
            {ω | srcFineAt p.d (e24SplitScale U.γ (dyScale m)) ω ∉
              {h : Distribution p.d | S11EventsAt p s h
                (s11AnnularInner U.a0 (s11DyadicAnnulus q m))
                (s11AnnularOuter U.b0 (s11DyadicAnnulus q m))
                (B_band (s11AnnularInner U.a1 (s11DyadicAnnulus q m))
                  (s11AnnularOuter U.b1 (s11DyadicAnnulus q m))) (U.menu q m)
                (Real.toNNReal (Real.exp (p.ξ.1 * (2 * (θ.2 : ℝ)))) * U.C0 θ.1)}}
          | _, _ => (∅ : Set SrcΩ)) :=
      funext fun i => U.bad_eq hε θ (r i) (η i) (z i)
    exact he ▸ h

/-- The per-sequence unit-scale input along `ε`. -/
def toUnitInput {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) :
    S11SrcProp112UnitInput p ε where
  D := U.toData hε
  menu_covariant := U.menu_covariant
  measurable_unit := fun s C => U.measurable_events s 0 0 C
  unit_small := fun qq hqq => by
    obtain ⟨θ, hθ⟩ := U.unit_small qq hqq
    refine ⟨θ, fun m n hn => hθ _ ?_⟩
    have h1 := U.nminOf_spec hε m n hn
    have hr := (dyScale m).2
    show (ε n).1 / (dyScale m).1 ≤ U.s₀
    rw [div_le_iff₀ hr]
    exact h1

end S11UnitProp112

/-- **`S11Prop112A` along every cutoff sequence** from the cutoff-free unit-scale input: the field
`I2` of `XferS11InputsA` and the field `prop112` of `Theorem12OpenInputs5A`. -/
theorem s11Prop112A_of_unit {p : Parameters} (U : S11UnitProp112 p) :
    ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112A p ε) :=
  fun _ hε => ⟨(U.toUnitInput hε).toA⟩

/-- Hence S11's annular block input along every cutoff sequence. -/
theorem s11_block_of_unit {p : Parameters} (U : S11UnitProp112 p) {ε : ℕ → Scale}
    (hε : Tendsto ε atTop smallScales) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ θ : ℕ → U.Θ₀ × ℕ, ∃ M : ℕ → ℝ,
      S11AnnularBlockInput (fieldLaw p) L
        (fun k n z m h => (U.toT hε).bit (θ k) (M k) n z m h) :=
  (U.toUnitInput hε).block

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.S11UnitProp112.toUnitInput
#print axioms PositiveQMetric.S11.s11Prop112A_of_unit
#print axioms PositiveQMetric.S11.s11_block_of_unit
