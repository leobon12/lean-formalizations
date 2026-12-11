import PositiveQMetric.S11.EventMeasurable
import PositiveQMetric.S12.FineLocality
import PositiveQMetric.S10.B_16Noise

/-!
# Lemma 2.9's locality for S11's fine-failure labels

Packet PR-SV-11 round 8. S11's events at cutoff `s` for a distribution-valued map `G` depend only
on the mollified field `G ∗ ρ_s` on the band and the working set (`s11_events_diff` with a zero
oscillation and the slack lemma). Hence (`measurableSet_s11EventsAt_of_local`) the event set is
measurable for every σ-algebra in which `ω ↦ (G ω ∗ ρ_s)(x)` is measurable at every point `x` of a
compact set containing the band and the working set.

For the source model's fine field below the split scale `γ 2^{-m}`, S12's buffer lemma
(`IsFineVersion.measurable_mollify_on_buffer`) gives that measurability in the fine noise on the
`(srcR γ 2^{-m} + (Rρ + 1) s₀ 2^{-m})`-thickening of the template band, at every allowed cutoff
`s ≤ s₀ 2^{-m}`. When `srcR γ + (Rρ + 1) s₀ ≤ a1/2`, that thickening lies in the footprint shell
`ratPt q + 2^{-m} {a1/2 < |u|_∞ < b1 + a1}` (`template_thickening_subset_footprint`). So the field
`permitted` of `S11UnitProp112Core` holds (`S11UnitProp112Small.toCore`), and Proposition 11.2 at
unit scale for the fine field (`unit_small`) is the one named input left in the cutoff-free input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

namespace PositiveQMetric.S11

open Assembly

/-- **Locality of S11's events.** If `ω ↦ (G ω ∗ ρ_ε)(x)` is measurable at every point `x` of a
compact set containing the band and the working set, the set of `ω` for which S11's events hold
for `G ω` is measurable. -/
theorem measurableSet_s11EventsAt_of_local (p : Parameters) (ε : Scale)
    {inner outer : RationalCube p.d} {K : Set (Space p.d)} {F : Finset (Fin p.d → ℚ)}
    {C0 : ℝ≥0} {K' : Set (Space p.d)} (hK' : IsCompact K') (hband : B_band inner outer ⊆ K')
    (hK : K ⊆ K') {Ω : Type*} [mΩ : MeasurableSpace Ω] (G : Ω → Distribution p.d)
    (hG : ∀ x ∈ K', Measurable fun ω => mollify p.ρ ε (G ω) x) :
    MeasurableSet {ω | S11EventsAt p ε (G ω) inner outer K F C0} := by
  have : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
  set E := {h : Distribution p.d | S11EventsAt p ε h inner outer K F C0} with hEdef
  let res : Distribution p.d → C(K', ℝ) := fun h => (mollifiedField p.ρ ε h).restrict K'
  have hres : Measurable fun ω => res (G ω) :=
    ContinuousMap.measurable_iff_eval.2 fun x => hG x.1 x.2
  let η : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hη : ∀ j, 0 < η j := fun j => by positivity
  let O : ℕ → C(K', ℝ) → Set C(K', ℝ) := fun j f =>
    (fun g => g - f) ⁻¹' {g : C(K', ℝ) | MapsTo g univ (ball 0 (η j))}
  have hO : ∀ j f, IsOpen (O j f) := fun j f =>
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_ball).preimage
      (continuous_sub_right f)
  let Uj : ℕ → Set Ω := fun j => (fun ω => res (G ω)) ⁻¹' (⋃ h ∈ E, O j (res h))
  have hUj : ∀ j, MeasurableSet (Uj j) := fun j =>
    hres (isOpen_biUnion fun h _ => hO j _).measurableSet
  have hEq : {ω | S11EventsAt p ε (G ω) inner outer K F C0} = ⋂ j, Uj j := by
    ext ω
    constructor
    · intro hω
      refine mem_iInter.2 fun j => mem_preimage.2 (mem_biUnion (x := G ω) hω ?_)
      intro x _
      simp only [sub_self, ContinuousMap.zero_apply]
      exact mem_ball_self (hη j)
    · intro hω
      refine s11_events_of_slack p ε (G ω) fun δ hδ => ?_
      obtain ⟨j, hj⟩ := exists_exp_const_le p.ξ.1 C0 hδ
      refine ⟨_, hj, ?_⟩
      have hj' := mem_iInter.1 hω j
      simp only [Uj, mem_preimage, mem_iUnion] at hj'
      obtain ⟨h, hhE, hmaps⟩ := hj'
      have hbd : ∀ x ∈ K',
          |(mollifiedField p.ρ ε (G ω) - mollifiedField p.ρ ε h) x| < η j := by
        intro x hx
        have := hmaps (mem_univ ⟨x, hx⟩)
        rwa [mem_ball_zero_iff, Real.norm_eq_abs] at this
      refine s11_events_diff p ε h (G ω) (lo := -η j) (M := 2 * η j) (fun x hx => ?_)
        (fun x hx => ?_) hhE
      · have := hbd x (hband hx)
        linarith [neg_abs_le ((mollifiedField p.ρ ε (G ω) - mollifiedField p.ρ ε h) x)]
      · have := hbd x (hK hx)
        linarith [le_abs_self ((mollifiedField p.ρ ε (G ω) - mollifiedField p.ρ ε h) x)]
  rw [hEq]
  exact MeasurableSet.iInter hUj

/-- The side of the dyadic template annulus is `2^{-m}`. -/
theorem s11DyadicAnnulus_side {d : ℕ} (q : Fin d → ℚ) (m : ℕ) :
    (((s11DyadicAnnulus q m).2.1.1 : ℚ) : ℝ) = (dyScale m).1 := by
  simp [s11DyadicAnnulus, dyScale, one_div, inv_pow]

/-- **The buffered template band lies in the footprint shell.** -/
theorem template_thickening_subset_footprint {d : ℕ} (a1 a0 b0 b1 : {r : ℚ // 0 < r})
    (h10 : a1.1 < a0.1) (h01 : b0.1 < b1.1) (q : Fin d → ℚ) (m : ℕ) {t : ℝ}
    (ht : t ≤ (a1.1 : ℝ) / 2 * (dyScale m).1) {δ : ℝ} (hδ : 0 < δ) :
    thickening t (B_band (s11AnnularInner a0 (s11DyadicAnnulus q m))
        (s11AnnularOuter b0 (s11DyadicAnnulus q m)) ∪
      B_band (s11AnnularInner a1 (s11DyadicAnnulus q m))
        (s11AnnularOuter b1 (s11DyadicAnnulus q m))) ⊆
      e24Footprint {u : Rd d | (a1.1 : ℝ) / 2 < ‖WithLp.ofLp u‖ ∧
        ‖WithLp.ofLp u‖ < (b1.1 : ℝ) + a1.1} δ (ratPt q) (dyScale m) := by
  intro y hy
  obtain ⟨y0, hy0, hdist⟩ := mem_thickening_iff.1 hy
  set r := (dyScale m).1 with hrdef
  have hr : 0 < r := (dyScale m).2
  have hside := s11DyadicAnnulus_side q m
  have ha10 : (a1.1 : ℝ) < a0.1 := by exact_mod_cast h10
  have hb01 : (b0.1 : ℝ) < b1.1 := by exact_mod_cast h01
  have ha1 : (0 : ℝ) < a1.1 := by exact_mod_cast a1.2
  have hb : (∃ i, (a1.1 : ℝ) * r ≤ |y0 i - ratPt q i|) ∧
      ∀ i, |y0 i - ratPt q i| ≤ (b1.1 : ℝ) * r := by
    rcases hy0 with h | h
    · obtain ⟨⟨i, hi⟩, hall⟩ := B_band_shell a0 b0 (s11DyadicAnnulus q m) y0 h
      rw [hside] at hi hall
      refine ⟨⟨i, le_trans ?_ hi⟩, fun i => (hall i).trans ?_⟩
      · exact mul_le_mul_of_nonneg_right ha10.le hr.le
      · exact mul_le_mul_of_nonneg_right hb01.le hr.le
    · obtain ⟨⟨i, hi⟩, hall⟩ := B_band_shell a1 b1 (s11DyadicAnnulus q m) y0 h
      rw [hside] at hi hall
      exact ⟨⟨i, hi⟩, hall⟩
  have hcoord : ∀ i, |y i - y0 i| < t := fun i =>
    lt_of_le_of_lt (by rw [← Real.dist_eq]; exact PiLp.dist_apply_le y y0 i) hdist
  have hval : ∀ i, ‖(WithLp.ofLp (r⁻¹ • (y - ratPt q))) i‖ = |y i - ratPt q i| / r := by
    intro i
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hr]
    rw [div_eq_inv_mul]
  refine ⟨r⁻¹ • (y - ratPt q), ⟨?_, ?_⟩, 0, by rw [norm_zero]; positivity, ?_⟩
  · obtain ⟨i, hi⟩ := hb.1
    have h1 : |y0 i - ratPt q i| ≤ |y i - ratPt q i| + |y i - y0 i| := by
      have := abs_sub_le (y0 i) (y i) (ratPt q i)
      rw [abs_sub_comm (y0 i) (y i)] at this
      linarith
    have h2 : (a1.1 : ℝ) / 2 * r < |y i - ratPt q i| := by
      have := hcoord i
      nlinarith
    calc (a1.1 : ℝ) / 2 < |y i - ratPt q i| / r := by rw [lt_div_iff₀ hr]; exact h2
      _ = ‖(WithLp.ofLp (r⁻¹ • (y - ratPt q))) i‖ := (hval i).symm
      _ ≤ ‖WithLp.ofLp (r⁻¹ • (y - ratPt q))‖ := norm_le_pi_norm _ i
  · have hpos : (0 : ℝ) < (b1.1 : ℝ) + a1.1 := by
      have : (0 : ℝ) < b1.1 := by exact_mod_cast b1.2
      linarith
    refine (pi_norm_lt_iff hpos).2 fun i => ?_
    rw [hval i, div_lt_iff₀ hr]
    have h1 : |y i - ratPt q i| ≤ |y0 i - ratPt q i| + |y i - y0 i| := by
      have := abs_sub_le (y i) (y0 i) (ratPt q i)
      linarith
    have := hcoord i
    have := hb.2 i
    nlinarith
  · rw [add_zero, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-- **The cutoff-free unit-scale input with Lemma 2.9's locality proved.** The template data of
`S11UnitProp112Core`, a mollifier support radius `Rρ`, split factor `γ` and cutoff ratio `s₀` small
against the inner template radius (`srcR γ + (Rρ + 1) s₀ ≤ a1/2`, `hsmall`), and Proposition 11.2
at unit scale for the fine field below `γ`, uniformly over cutoffs `≤ s₀` (`unit_small`, the one
named input). The footprint shell is `a1/2 < |u|_∞ < b1 + a1` with margin `δ = a1/32`. -/
structure S11UnitProp112Small (p : Parameters) where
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
  /-- A support radius of the mollifier. -/
  Rρ : ℝ
  hRρ0 : 0 ≤ Rρ
  hRρ : ∀ z ∈ tsupport (p.ρ.1 : Space p.d → ℝ), ‖z‖ ≤ Rρ
  /-- The split scale and the cutoffs leave the template band inside the footprint shell. -/
  hsmall : srcR p.d * γ.1 + (Rρ + 1) * s₀ ≤ (a1.1 : ℝ) / 2
  /-- Named input: **Proposition 11.2 at unit scale** for the fine field below `γ`, uniformly
  over the cutoffs `s ≤ s₀`. -/
  unit_small : ∀ qq : ℝ, 0 < qq → ∃ θ : Θ₀, ∀ s : Scale, s.1 ≤ s₀ →
    srcP.real {ω | srcFineAt p.d γ ω ∉ {h : Distribution p.d | S11EventsAt p s h
      (s11AnnularInner a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))) (menu 0 0) (C0 θ)}} ≤ qq

namespace S11UnitProp112Small

variable {p : Parameters} (U : S11UnitProp112Small p)

/-- The source model's fine field below a split scale is a fine version. -/
theorem srcFine_isFine (c : Scale) :
    IsFineVersion srcP (srcW p.d) (srcKernel p.d) c (srcFineAt p.d c) :=
  S13.srcFine_isFineVersion (srcW_spec p.d) (srcKernel p.d) (srcH_measurable p.d)
    (srcH_pairing p.d) (fun b ω => srcY_continuous p.d b ω) (srcY_measurable p.d)
    (srcY_ae p.d) c

/-- **`S11UnitProp112Core` with Lemma 2.9's locality (`permitted`) proved.** -/
def toCore : S11UnitProp112Core p :=
  { U with
    la := (U.a1.1 : ℝ) / 2
    lb := (U.b1.1 : ℝ) + U.a1.1
    δ := (U.a1.1 : ℝ) / 32
    hla := by have : (0 : ℝ) < U.a1.1 := by exact_mod_cast U.a1.2
              positivity
    hlab := by
      have : (0 : ℝ) < U.a1.1 := by exact_mod_cast U.a1.2
      have : (0 : ℝ) < U.b1.1 := by exact_mod_cast U.b1.2
      linarith
    hδ := by have : (0 : ℝ) < U.a1.1 := by exact_mod_cast U.a1.2
             positivity
    hδsmall := by
      have : (0 : ℝ) < U.a1.1 := by exact_mod_cast U.a1.2
      linarith
    U := {u : Rd p.d | (U.a1.1 : ℝ) / 2 < ‖WithLp.ofLp u‖ ∧
      ‖WithLp.ofLp u‖ < (U.b1.1 : ℝ) + U.a1.1}
    hU := fun _ hu => hu
    permitted := by
      intro θ N r z o hallow hdisj
      have ha1 : (0 : ℝ) < U.a1.1 := by exact_mod_cast U.a1.2
      refine ⟨fun i => ?_, Or.inl fun i => ?_⟩
      · beta_reduce
        split
        · exact (measurable_srcFineAt p.d _
            (s11_template_events_measurable p U.a1 U.a0 U.b0 U.b1 U.menu _ _ _ _)).compl
        · exact MeasurableSet.empty
      · beta_reduce
        split
        · rename_i s m q ho hd
          obtain ⟨hr, hz⟩ := srcDecode_some hd
          have hs := hallow i s ho m q hd
          set c := e24SplitScale U.γ (dyScale m) with hcdef
          have hrpos : 0 < (dyScale m).1 := (dyScale m).2
          have hcut : s.1 * U.Rρ < (U.Rρ + 1) * U.s₀ * (dyScale m).1 := by
            have h1 : s.1 * U.Rρ ≤ U.s₀ * (dyScale m).1 * U.Rρ :=
              mul_le_mul_of_nonneg_right hs U.hRρ0
            have h2 : 0 < U.s₀ * (dyScale m).1 := mul_pos U.hs₀ hrpos
            nlinarith
          have hsub := template_thickening_subset_footprint U.a1 U.a0 U.b0 U.b1 U.lt10 U.lt01 q m
            (t := srcR p.d * c.1 + (U.Rρ + 1) * U.s₀ * (dyScale m).1)
            (by
              have := mul_le_mul_of_nonneg_right U.hsmall hrpos.le
              have hc : c.1 = U.γ.1 * (dyScale m).1 := rfl
              rw [hc]
              nlinarith)
            (δ := (U.a1.1 : ℝ) / 32) (by positivity)
          beta_reduce
          rw [hr, hz]
          refine MeasurableSet.compl (measurableSet_s11EventsAt_of_local
            (mΩ := HigherDimLQGMetric.wnsSigma srcP (srcW p.d)
              (e24Footprint {u : Rd p.d | (U.a1.1 : ℝ) / 2 < ‖WithLp.ofLp u‖ ∧
                ‖WithLp.ofLp u‖ < (U.b1.1 : ℝ) + U.a1.1} ((U.a1.1 : ℝ) / 32) (ratPt q) (dyScale m))
              (e24SplitScale U.γ (dyScale m)).1) p s
            ((isCompact_B_band _ _).union (isCompact_B_band _ _)) subset_union_left
            subset_union_right (srcFineAt p.d c) fun x hx => ?_)
          exact ((srcFine_isFine c).measurable_mollify_on_buffer s p.ρ (srcR_spec p.d) U.hRρ
            hcut hx).mono (s10b_wnsSigma_mono hsub _) le_rfl
        · exact MeasurableSpace.measurableSet_empty _ }

include U in
/-- **`S11Prop112A` along every cutoff sequence** from `S11UnitProp112Small`. -/
theorem s11Prop112A_of_unitSmall {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) :
    Nonempty (S11Prop112A p ε) :=
  s11Prop112A_of_unitCore U.toCore hε

end S11UnitProp112Small

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.measurableSet_s11EventsAt_of_local
#print axioms PositiveQMetric.S11.template_thickening_subset_footprint
#print axioms PositiveQMetric.S11.S11UnitProp112Small.toCore
#print axioms PositiveQMetric.S11.S11UnitProp112Small.s11Prop112A_of_unitSmall
