import PositiveQMetric.S11.LFPPRealization
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S11.LFPPRealization` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly

local instance instA112_LFPPRealization_1 {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}

namespace S11LFPPCouplingA

variable (C : S11LFPPCouplingA p ε I2 I8)

/-- The good event: all graph relations, all coordinate convergences, and the almost-sure facts
of SV-11.2–SV-11.4 and SV-11.9 for the density parameter `k₀`. -/
def Good (k₀ : ℕ) (ω : C.Ω) : Prop :=
  (∀ k, C.Zk k ω = lfppArrayA p ε I2 I8 C.θ C.M (C.φ k) (C.hk k ω)) ∧
  (∀ i, Tendsto (fun k => C.Zk k ω i) atTop (𝓝 (C.Z ω i))) ∧
  (∀ U : RationalCube p.d, 0 < C.scalLim (bIdx U (boundaryDoubleCube U)) ω) ∧
  Tendsto (fun j : ℕ => C.scalLim (bIdx (bigCube p.d j) (bigCube p.d (j + 1))) ω) atTop (𝓝 ∞) ∧
  (∀ x y : Fin p.d → ℚ, C.scalLim (pIdx x y) ω < ∞) ∧
  (∀ c : I8.Core, C.scalLim (cIdx c) ω < ∞) ∧
  (∀ (x : Space p.d) (N : ℕ) (r : ℝ), 0 < r →
    ∃ ann : Fin N → S11AnnularIndex p.d,
      (∀ i, ann i = s11DyadicAnnulus (ann i).1 (ann i).2.2) ∧
      (∀ i, C.bitLim (aIdx k₀ (ann i).1 (ann i).2.2) ω = true) ∧
      (∀ i, x ∈ (s11AnnularInner I2.a1 (ann i)).openSet) ∧
      (∀ i, B_band (s11AnnularInner I2.a1 (ann i)) (s11AnnularOuter I2.b1 (ann i)) ⊆
        HigherDimLFPP.DGZ.obox x r) ∧
      Pairwise (fun i j => Disjoint
        (B_band (s11AnnularInner I2.a1 (ann i)) (s11AnnularOuter I2.b1 (ann i)))
        (B_band (s11AnnularInner I2.a1 (ann j)) (s11AnnularOuter I2.b1 (ann j))))) ∧
  (∀ z : Fin p.d → ℚ, ∀ᶠ k in atTop,
    ((k / C.L + 1 : ℕ) : ℝ) / 2 ≤
      (((Finset.univ : Finset (Fin (k / C.L + 1))).filter
        (fun i => C.bitLim (aIdx k₀ z (k + C.L * i.val)) ω = true)).card : ℝ)) ∧
  (∀ x₀ : Fin p.d → ℚ,
    Tendsto (fun j => (I2.menu x₀ j).sup (fun v => C.scalLim (pIdx x₀ v) ω)) atTop (𝓝 0))

/-- The good event has full probability for the density parameter of SV-11.3. -/
theorem ae_good (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p)
    (I3 : S11PointMomentLFPP p) : ∃ k₀ : ℕ, ∀ᵐ ω ∂C.P, C.Good k₀ ω := by
  classical
  obtain ⟨k₀, hk₀⟩ := C.ae_density
  refine ⟨k₀, ?_⟩
  filter_upwards [C.ae_graph, C.conv, C.ae_annPos I2c hε, C.ae_large hQ hε I1 I2c,
    C.ae_ratFin I3 hε, C.ae_coreFin, hk₀, C.ae_menu I3 hε] with ω h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨h1, h2, h3, h4, h5, h6, h7.1, ?_, h8⟩
  convert h7.2

open Classical in
/-- The realization of §§12.1–12.4 at a good outcome of the actual coupling. -/
def realizationAt (k₀ : ℕ) (ω : C.Ω) (hω : C.Good k₀ ω) : S11Realization p.d where
  Dn k := prelimitMetric p (ε (C.φ k)) (C.hk k ω)
  isLength k := prelimitMetric_isLength p _ _
  b V W := C.scalLim (bIdx V W) ω
  boundary V W := (hω.2.1 (.inr (.inl (bIdx V W)))).congr fun k =>
    C.scal_eq_of_graph hω.1 k (bIdx V W)
  E := C.epiLim ω
  epi := by
    have ht : Tendsto (fun k => C.epik k ω) atTop (𝓝 (C.epiLim ω)) :=
      hω.2.1 (.inr (.inr (.inr ())))
    have heq : (fun k => C.epik k ω) =
        fun k => smoothDistanceEpigraph (prelimitMetric p (ε (C.φ k)) (C.hk k ω)) :=
      funext fun k => C.epik_eq_of_graph hω.1 k
    rw [heq] at ht
    exact ((Appendix.epigraph_topology (Space p.d × Space p.d)).2.2.2 _ _).mp ht
  annPos := hω.2.2.1
  large := hω.2.2.2.1
  R x y := C.scalLim (pIdx x y) ω
  ratConv x y := (hω.2.1 (.inr (.inl (pIdx x y)))).congr fun k =>
    C.scal_eq_of_graph hω.1 k (pIdx x y)
  ratFin := hω.2.2.2.2.1
  A := S11AnnularIndex p.d
  inner0 := s11AnnularInner I2.a0
  outer0 := s11AnnularOuter I2.b0
  inner1 := s11AnnularInner I2.a1
  outer1 := s11AnnularOuter I2.b1
  work A := B_band (s11AnnularInner I2.a1 A) (s11AnnularOuter I2.b1 A)
  success A := A = s11DyadicAnnulus A.1 A.2.2 ∧ C.bitLim (aIdx k₀ A.1 A.2.2) ω = true
  menu A := I2.menu A.1 A.2.2
  C0 := I2.C0 (C.θ k₀) (C.M k₀)
  workCompact A := isCompact_B_band _ _
  h10 A := closure_cube_subset A.1 (factor_lt I2.lt10 A.2.1)
  h00 A := closure_cube_subset A.1 (factor_lt I2.lt00 A.2.1)
  h01 A := closure_cube_subset A.1 (factor_lt I2.lt01 A.2.1)
  band A := subset_rfl
  density x N r hr := by
    obtain ⟨ann, hdy, hbit, hx, hw, hd⟩ := hω.2.2.2.2.2.2.1 x N r hr
    exact ⟨ann, fun i => ⟨hdy i, hbit i⟩, hx, hw, hd⟩
  exactCenter q N r hr δ hδ := by
    obtain ⟨Cg, hCg, hmesh⟩ := exists_mesh I2.a1
    have hb : (0 : ℝ) < I2.b1.1 := by exact_mod_cast I2.b1.2
    obtain ⟨ann, hz, hdy, hs, hg, hi, hw, hd⟩ := s11_exact_center_dyadic_with_property C.hL
      hCg I2.a1 hb hmesh (fun z m => C.bitLim (aIdx k₀ z m) ω = true)
      (by convert hω.2.2.2.2.2.2.2.1)
      (fun z m => (I2.menu z m).sup (fun v => C.scalLim (pIdx z v) ω) < δ)
      (fun z => (hω.2.2.2.2.2.2.2.2 z).eventually (gt_mem_nhds hδ))
      (fun A => B_band (s11AnnularInner I2.a1 A) (s11AnnularOuter I2.b1 A))
      (fun A y hy => B_band_shell I2.a1 I2.b1 A y hy) q N r hr
    refine ⟨ann, fun i => ⟨hdy i, hs i⟩, hi, hw, hd, fun i v hv => ?_⟩
    have hgi := hg i
    change v ∈ I2.menu (ann i).1 (ann i).2.2 at hv
    rw [hz i] at hgi hv
    exact (Finset.le_sup (f := fun v => C.scalLim (pIdx q v) ω) hv).trans_lt hgi
  attach A hA := by
    obtain ⟨hdy, hbit⟩ := hA
    have hev := s11_bit_eventually_eq (hω.2.1 (.inr (.inr (.inl (aIdx k₀ A.1 A.2.2)))))
    filter_upwards [hev] with k hk
    have hk' : I2.bit (C.θ k₀) (C.M k₀) (C.φ k) A.1 A.2.2 (C.hk k ω) = true := by
      rw [← C.bitk_eq_of_graph hω.1 k k₀ A.1 A.2.2]
      exact hk.trans hbit
    have he := (I2.events _ _ _ A.1 A.2.2 _ hk').1
    rw [← hdy] at he
    exact he
  connect A hA := by
    obtain ⟨hdy, hbit⟩ := hA
    have hev := s11_bit_eventually_eq (hω.2.1 (.inr (.inr (.inl (aIdx k₀ A.1 A.2.2)))))
    filter_upwards [hev] with k hk
    have hk' : I2.bit (C.θ k₀) (C.M k₀) (C.φ k) A.1 A.2.2 (C.hk k ω) = true := by
      rw [← C.bitk_eq_of_graph hω.1 k k₀ A.1 A.2.2]
      exact hk.trans hbit
    have he := (I2.events _ _ _ A.1 A.2.2 _ hk').2
    rw [← hdy] at he
    exact he

/-- The limiting metric of the realization is the retained epigraph coordinate. -/
theorem realizationAt_metric (k₀ : ℕ) (ω : C.Ω) (hω : C.Good k₀ ω) (hd : 0 < p.d)
    (z : Space p.d × Space p.d) : (C.realizationAt k₀ ω hω).metric hd z = C.epiLim ω z :=
  ((C.realizationAt k₀ ω hω).prop_12_3 hd).2.2.2.1 z

/-- Proposition 8.2's network estimate for the realization, at every core index. -/
theorem realizationAt_core (k₀ : ℕ) (ω : C.Ω) (hω : C.Good k₀ ω) (c : I8.Core) :
    B_PrelimitCoreNetworkInput (C.realizationAt k₀ ω hω).Dext (I8.Ipre c) (I8.Opre c) (I8.K c)
      (fun k => I8.α c (C.φ k)) (fun k => C.scal k (cIdx c) ω) := by
  have hnet := C.mono.tendsto_atTop.eventually (I8.network c)
  filter_upwards [hnet] with k hk
  have h := hk (C.hk k ω)
  rw [C.scal_eq_of_graph hω.1 k (cIdx c)]
  exact h

end S11LFPPCouplingA

/-- §§12.1–12.4 for the actual LFPP. For every cutoff sequence there is the enhanced coupling of
SV-11.2, a density parameter `k₀` and, almost surely, a realization whose prelimit metrics are the
normalized LFPP metrics of the coupled field copies, whose limit is the retained epigraph
coordinate, and whose core masses carry Proposition 8.2's estimate with finite limits. -/
theorem s11_lfpp_constructionA (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p)
    (I3 : S11PointMomentLFPP p) (I2 : S11Prop112A p ε) (I8 : S11Prop82 p ε) :
    ∃ C : S11LFPPCouplingA p ε I2 I8,
      (∀ k, Measurable (C.hk k) ∧ C.P.map (C.hk k) = fieldLaw p) ∧
      Measurable C.hlim ∧ C.P.map C.hlim = fieldLaw p ∧ Measurable C.epiLim ∧
      ∀ᵐ ω ∂C.P, ∃ ρ : S11Realization p.d,
        (∀ k, ρ.Dn k = prelimitMetric p (ε (C.φ k)) (C.hk k ω)) ∧
        (∀ z, ρ.metric (by have := p.dimension; omega) z = C.epiLim ω z) ∧
        ∀ c : I8.Core,
          B_PrelimitCoreNetworkInput ρ.Dext (I8.Ipre c) (I8.Opre c) (I8.K c)
            (fun k => I8.α c (C.φ k)) (fun k => C.scal k (S11LFPPCouplingA.cIdx c) ω) ∧
          Tendsto (fun k => C.scal k (S11LFPPCouplingA.cIdx c) ω) atTop
            (𝓝 (C.scalLim (S11LFPPCouplingA.cIdx c) ω)) ∧
          C.scalLim (S11LFPPCouplingA.cIdx c) ω < ∞ := by
  obtain ⟨C⟩ := exists_lfppCouplingA I2 I8
  obtain ⟨k₀, hk₀⟩ := C.ae_good hQ hε I1 I2c I3
  refine ⟨C, fun k => ⟨C.measurable_hk k, C.hk_law k⟩, C.measurable_hlim, C.hlim_law,
    C.measurable_epiLim, ?_⟩
  filter_upwards [hk₀] with ω hω
  refine ⟨C.realizationAt k₀ ω hω, fun k => rfl, C.realizationAt_metric k₀ ω hω _,
    fun c => ⟨C.realizationAt_core k₀ ω hω c, hω.2.1 (.inr (.inl (S11LFPPCouplingA.cIdx c))),
      hω.2.2.2.2.2.1 c⟩⟩

end PositiveQMetric.S11

