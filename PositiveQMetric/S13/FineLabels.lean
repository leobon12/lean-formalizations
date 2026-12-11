import PositiveQMetric.S13.FineMetricLaw
import PositiveQMetric.S13.FineLocality
import PositiveQMetric.Field.FineLocal
import PositiveQMetric.S13.StrongGeometry
import PositiveQMetric.S13.WeylShell
import PositiveQMetric.S13.Lemma13_1
import HigherDimLQGMetric.Markov.Sigma
import HigherDimLQGMetric.LGF.Law
import HigherDimLQGMetric.Field.StandardBorel
import LQGMetric.Prob.PolishContinuousMap
import HigherDimLFPP.Perc.Defs

/-!
# Finite-range fine labels

Blueprint SV-13.12, paper Lemma 13.2, text lines 2818–2829: "Locality for the
shifted field `h − H_m` makes these variables finitely dependent on the
rescaled lattice." The fine field `X = F s` is the actual unpinned
distribution-valued fine version below the cutoff `s`; the whole smooth
correction `G s` (including the pinning scalar) may depend on it.

* `shifted_cross_local_version`: the crossing of the actual metric of a
  shifted field `X = h − G` has a version which is a Borel function of the
  restriction of `X` to any open buffer of the shell. The a.s. statements are
  derived on the standard Borel joint law of `(X, G)` (A.8 selection), so no
  uncountable infimum of measurable functions is treated as measurable.
* `fine_restrictTo_le_noise`: restrictions of the fine field are measurable in
  the completed fine noise of their kernel neighbourhood.
* `fine_labels_productBound`: lattice labels `{Cross(D_{F s}; s u, s, 2s) < t}`
  on the mesh-`s` lattice, masked by any finite inspection set, satisfy the
  Peierls product bound with one dependence range `R₀` for every `s` and `t`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc

namespace PositiveQMetric.S13

local instance (p : Assembly.Parameters) : NeZero p.d := ⟨by have := p.dimension; omega⟩
local instance (d : ℕ) : PolishSpace C(Space d, ℝ) := LQGMetric.polishSpace_continuousMap _ _

/-- A measurable map whose image law is the whole-space LGF law of `id` is a
whole-space LGF. -/
theorem isWholeSpaceLGF_of_map {d : ℕ} {A : Type*} [MeasurableSpace A] {ν : Measure A}
    {H : A → Distribution d} (hH : Measurable H)
    (hlaw : IsWholeSpaceLGF (id : Distribution d → Distribution d) (ν.map H)) :
    IsWholeSpaceLGF H ν where
  measurable := hH
  gaussian := by
    refine ⟨fun I => ?_⟩
    have hX : Measurable fun k : Distribution d => I.restrict fun φ : TestRd0 d => id k φ.1 :=
      measurable_pi_iff.2 fun i => measurable_distOn_apply _
    have h1 := hlaw.gaussian.hasGaussianLaw I
    refine ⟨(hX.comp hH).aemeasurable, ?_⟩
    have h2 := h1.isGaussian_map
    rw [Measure.map_map hX hH] at h2
    exact h2
  centered := fun φ =>
    (integral_map (f := fun k : Distribution d => k φ.1) hH.aemeasurable
      (measurable_distOn_apply φ.1).aestronglyMeasurable).symm.trans (hlaw.centered φ)
  covariance_eq := fun φ ψ =>
    (covariance_map (X := fun k : Distribution d => k φ.1) (Y := fun k : Distribution d => k ψ.1)
      (measurable_distOn_apply φ.1).aestronglyMeasurable
      (measurable_distOn_apply ψ.1).aestronglyMeasurable hH.aemeasurable).symm.trans
      (hlaw.covariance_eq φ ψ)

/-- A.8 in factorized form: a Borel function on the local coordinate space. -/
theorem local_version_factor {A B C : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace B] [StandardBorelSpace B]
    [MeasurableSpace C] (μ : Measure A) [IsFiniteMeasure μ]
    (r : A → B) (hr : Measurable r) (f : A → C) (hf : Measurable f)
    {S : Set A} (hS : MeasurableSet S) (hconull : ∀ᵐ a ∂μ, a ∈ S)
    (hconst : ∀ a ∈ S, ∀ a' ∈ S, r a = r a' → f a = f a') :
    ∃ Y : B → C, Measurable Y ∧ (fun a => Y (r a)) =ᵐ[μ] f := by
  let := upgradeStandardBorel A
  let := upgradeStandardBorel B
  let R : Set (B × A) := {p | p.2 ∈ S ∧ r p.2 = p.1}
  have hR : MeasurableSet R := (hS.preimage measurable_snd).inter
    (measurableSet_eq_fun (hr.comp measurable_snd) measurable_fst)
  obtain ⟨s, hs, hselect⟩ := Appendix.lemmaA8_selection_borel_version hR.analyticSet (μ.map r)
  refine ⟨f ∘ s, hf.comp hs, ?_⟩
  have hsel := ae_of_ae_map hr.aemeasurable hselect
  filter_upwards [hconull, hsel] with a ha hsel
  have hmem : r a ∈ Prod.fst '' R := ⟨(r a, a), ⟨ha, rfl⟩, rfl⟩
  have hsa := hsel hmem
  exact hconst (s (r a)) hsa.1 a ha hsa.2

/-- SV-13.12: the crossing of the actual metric of a shifted field `X = h − G`,
with `G` continuous and possibly dependent on `X`, has a version which is a
Borel function of `X|_U` for every open buffer `U` of the closed shell. -/
theorem shifted_cross_local_version (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q) (hc : StrongCovarianceAt p Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution p.d) (hh : IsNormalizedLGF h P)
    (X : Ω → Distribution p.d) (hX : Measurable X)
    (G : Ω → C(Space p.d, ℝ)) (hG : Measurable G)
    (hdec : ∀ᵐ ω ∂P, h ω = addFun (X ω) (G ω))
    (z : Space p.d) {a b : ℝ} (hab : a < b)
    (U : TopologicalSpace.Opens (Space p.d)) (hU : cbox z b \ obox z a ⊆ U) :
    ∃ Y : DistOn U → ℝ≥0∞, Measurable Y ∧
      ∀ᵐ ω ∂P, Y (restrictTo U (X ω)) = cross (D (X ω)).toExtMetric z a b := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  let μ := normLGFLaw p.d
  let := (normLGFLaw_spec_holds p.d hd).1
  have hbase := (normLGFLaw_spec_holds p.d hd).2.1
  have hcov : ∀ r : Scale, ∀ᵐ g ∂μ, ∀ x y : Space p.d,
      D g (r.1 • x, r.1 • y) = D (addConst (affineComp r.1 0 g)
        (Q * Real.log r.1)) (x, y) := by
    intro r
    simpa only [id_eq, add_zero] using hc μ id hbase.1.isLGFPlusCont r 0
  have hmap : P.map h = μ := wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ P hh
  let Ψ : Ω → Distribution p.d × C(Space p.d, ℝ) := fun ω => (X ω, G ω)
  have hΨ : Measurable Ψ := hX.prodMk hG
  let ν : Measure (Distribution p.d × C(Space p.d, ℝ)) := P.map Ψ
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).mpr inferInstance
  have : Nonempty (Distribution p.d × C(Space p.d, ℝ)) := ⟨(0, 0)⟩
  let H : Distribution p.d × C(Space p.d, ℝ) → Distribution p.d := fun q => addFun q.1 q.2
  have hHm : Measurable H := measurable_addFun
  have hνH : ν.map H = μ := by
    rw [Measure.map_map hHm hΨ, ← hmap]
    exact Measure.map_congr (hdec.mono fun ω hω => hω.symm)
  have hHlgf : IsWholeSpaceLGF H ν :=
    isWholeSpaceLGF_of_map hHm (by rw [hνH]; exact hbase.1)
  have hfst : IsLGFPlusCont (fun q : Distribution p.d × C(Space p.d, ℝ) => q.1) ν := by
    refine ⟨measurable_fst, fun q => -(q.2), measurable_snd.neg, ?_⟩
    have he : (fun q : Distribution p.d × C(Space p.d, ℝ) => q.1 - ofCont (-(q.2))) = H := by
      funext q
      simp only [H, addFun_def, ofCont_neg, sub_neg_eq_add]
    rw [he]
    exact hHlgf
  have hgeo := ae_comp_of_map_eq hHm.aemeasurable hνH (ae_strong_geometry p D hD hQ hcov)
  have hweyl := hD.weyl ν H hHlgf.isLGFPlusCont
  have hL := hD.length ν (fun q => q.1) hfst
  obtain ⟨Fn, _, hFn⟩ := hD.locality ν (fun q => q.1) hfst U
  let G0 : Set (Distribution p.d × C(Space p.d, ℝ)) := {q |
    Continuous (D q.1).toExtMetric.val ∧ (D q.1).toExtMetric.IsLength ∧
      ∀ e : U × U, Assembly.internal (D q.1) U e.1 e.2 = Fn (restrictTo U q.1) e}
  have hG0 : ∀ᵐ q ∂ν, q ∈ G0 := by
    filter_upwards [hgeo, hweyl, hL, hFn] with q hg hw hl hf
    refine ⟨?_, hl, hf⟩
    have hvalH : Continuous (D (H q)).toExtMetric.val := by
      apply (D (H q)).continuous_val_of_bounded_balls
      intro x
      refine (hg.2.1 x 1 ENNReal.one_lt_top).subset fun y hy => ?_
      change D (H q) (x, y) ≤ 1
      exact (le_of_eq ((D (H q)).toExtMetric.comm x y)).trans hy
    have heq : ∀ x y, D q.1 (x, y) = (D (H q)).toExtMetric.weightedDistOn
        (fun z => Real.exp (p.ξ.1 * (-(q.2)) z)) univ (x, y) := by
      intro x y
      have hw' := hw (-(q.2)) x y
      rwa [show addFun (H q) (-(q.2)) = q.1 from addFun_neg q.1 q.2] at hw'
    exact continuous_val_of_weighted (D (H q)) (D q.1) hvalH _
      (Real.continuous_exp.comp (continuous_const.mul (-(q.2)).continuous))
      (fun _ => Real.exp_pos _) heq
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hG0)
  let S := Nᶜ
  have hS : MeasurableSet S := hNm.compl
  have hSae : ∀ᵐ q ∂ν, q ∈ S := by
    change ∀ᵐ q ∂ν, q ∉ N
    exact ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hN0)
  have hSG : ∀ q ∈ S, q ∈ G0 := by
    intro q hq
    by_contra hn
    exact hq (hN hn)
  have htrim : ∀ q ∈ S,
      cross (D q.1).toExtMetric z a b = internalCross (D q.1).toExtMetric U z a b := by
    intro q hq
    exact cross_eq_internalCross (D q.1) (hSG q hq).2.1
      (fun hP _ => (hSG q hq).1.comp_continuousOn hP.2) z hab U hU
  have hconst : ∀ q ∈ S, ∀ q' ∈ S, restrictTo U q.1 = restrictTo U q'.1 →
      cross (D q.1).toExtMetric z a b = cross (D q'.1).toExtMetric z a b := by
    intro q hq q' hq' heq
    rw [htrim q hq, htrim q' hq']
    unfold internalCross ExtMetric.internalSetDist
    refine iInf_congr fun x => iInf_congr fun _ => iInf_congr fun y => iInf_congr fun _ => ?_
    exact ((hSG q hq).2.2 (x, y)).trans
      ((congrArg (fun t => Fn t (x, y)) heq).trans ((hSG q' hq').2.2 (x, y)).symm)
  have hrm : Measurable (fun q : Distribution p.d × C(Space p.d, ℝ) => restrictTo U q.1) :=
    (measurable_restrictTo U).comp measurable_fst
  have hfm : Measurable (fun q : Distribution p.d × C(Space p.d, ℝ) =>
      cross (D q.1).toExtMetric z a b) :=
    (measurable_cross_rule p D hD.borel z a b).comp measurable_fst
  obtain ⟨Y, hY, hYeq⟩ := local_version_factor ν _ hrm _ hfm hS hSae hconst
  refine ⟨Y, hY, ?_⟩
  have hset : MeasurableSet {q : Distribution p.d × C(Space p.d, ℝ) |
      Y (restrictTo U q.1) = cross (D q.1).toExtMetric z a b} :=
    measurableSet_eq_fun (hY.comp hrm) hfm
  exact (ae_map_iff hΨ.aemeasurable hset).mp hYeq

/-- Restrictions of a fine version are measurable in the completed fine noise
of the kernel neighbourhood of the restriction domain. -/
theorem fine_restrictTo_le_noise {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {b : Scale}
    {F : Ω → Distribution d} (hF : IsFineVersion P W K b F)
    {R : ℝ} (hR : ∀ v, R ≤ ‖v‖ → K.1 v = 0) (U : TopologicalSpace.Opens (Space d)) :
    MeasurableSpace.comap (fun ω => restrictTo U (F ω)) inferInstance ≤
      wnsSigma P W (noiseNeighborhood U (R * b.1)) b.1 := by
  change fieldSigmaRd F U ≤ _
  rw [markov_fieldSigmaRd_eq_iSup]
  refine iSup_le fun φ => ?_
  apply Measurable.comap_le
  have hsupp : tsupport ((TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) φ :
      Test d) : Space d → ℝ) ⊆ (U : Set (Space d)) := by
    rw [TestFunction.monoCLM_apply]
    simp only [le_refl, le_top, and_self, ↓reduceIte]
    exact TestFunction.tsupport_subset φ
  exact hF.measurable_pairing_local hR _ hsupp

/-- Disjoint kernel footprints of separated microscopic buffers. -/
theorem disjoint_fine_footprints {d : ℕ} {s R : ℝ} (hs : 0 < s) {R₀ : ℕ}
    (hR₀ : 2 * (3 + R) ≤ (R₀ : ℝ)) {u v : Zd d} (huv : ¬ WithinInf (R₀ : ℤ) u v) :
    Disjoint (noiseNeighborhood (obox (latPt s u) (3 * s)) (R * s))
      (noiseNeighborhood (obox (latPt s v) (3 * s)) (R * s)) := by
  rw [Set.disjoint_left]
  rintro y ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
  apply huv
  intro i
  have c₁ : |x₁ i - s * (u i : ℝ)| < 3 * s := hx₁ i
  have c₂ : |x₂ i - s * (v i : ℝ)| < 3 * s := hx₂ i
  have n₁ : |x₁ i - y i| < R * s := by
    have := PiLp.norm_apply_le (x₁ - y) i
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
    exact this.trans_lt h₁
  have n₂ : |x₂ i - y i| < R * s := by
    have := PiLp.norm_apply_le (x₂ - y) i
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
    exact this.trans_lt h₂
  have hlt0 : |s * (u i : ℝ) - s * (v i : ℝ)| < s * (2 * (3 + R)) := by
    rw [abs_lt] at c₁ c₂ n₁ n₂ ⊢
    constructor <;> linarith
  have hlt : s * |((u i : ℤ) : ℝ) - (v i : ℝ)| < s * (2 * (3 + R)) := by
    rwa [← mul_sub, abs_mul, abs_of_pos hs] at hlt0
  have hlt' : |((u i : ℤ) : ℝ) - (v i : ℝ)| < (R₀ : ℝ) :=
    (lt_of_mul_lt_mul_left hlt hs.le).trans_le hR₀
  have : |u i - v i| < (R₀ : ℤ) := by
    have h' : ((|u i - v i| : ℤ) : ℝ) < ((R₀ : ℤ) : ℝ) := by
      push_cast
      exact hlt'
    exact_mod_cast h'
  exact this.le

/-- SV-13.12: the masked fine lattice labels have one dependence range `R₀`,
independent of the scale `s`, the threshold `t` and the inspection set `A`. -/
theorem fine_labels_productBound (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q) (hc : StrongCovarianceAt p Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : WhiteNoiseIndex p.d → Ω → ℝ) (hW : IsWhiteNoise P W) (K : NoiseKernel p.d)
    (h : Ω → Distribution p.d) (hh : IsNormalizedLGF h P)
    (F : Scale → Ω → Distribution p.d) (hF : ∀ s, IsFineVersion P W K s (F s))
    (G : Scale → Ω → C(Space p.d, ℝ)) (hdec : FineDecompositionInput P h F G) :
    ∃ R₀ : ℕ, ∀ (s : Scale) (t : ℝ≥0∞) (A : Finset (Zd p.d)),
      ProductBound P (fun u => if u ∈ A then
        {ω | cross (D (F s ω)).toExtMetric (latPt s.1 u) s.1 (2 * s.1) < t} else ∅) R₀ := by
  classical
  obtain ⟨R, -, hR⟩ := HigherDimLFPP.IsLFPPKernel.exists_radius K.2
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge (2 * (3 + R))
  refine ⟨R₀, fun s t A => ?_⟩
  let Uo : Zd p.d → TopologicalSpace.Opens (Space p.d) := fun u =>
    ⟨obox (latPt s.1 u) (3 * s.1), HigherDimLFPP.DGZ.isOpen_obox _ _⟩
  let foot : Zd p.d → Set (Space p.d) := fun u => noiseNeighborhood (Uo u) (R * s.1)
  let E : Zd p.d → Set Ω := fun u => if u ∈ A then
    {ω | cross (D (F s ω)).toExtMetric (latPt s.1 u) s.1 (2 * s.1) < t} else ∅
  have hE : ∀ u, AEEventIn P (wnsSigma P W (foot u) s.1) (E u) := by
    intro u
    by_cases hu : u ∈ A
    · have hsh : cbox (latPt s.1 u) (2 * s.1) \ obox (latPt s.1 u) s.1 ⊆ (Uo u : Set _) :=
        fun x hx => HigherDimLQGMetric.DGZ.cbox_subset_obox
          (by linarith [s.2] : 2 * s.1 < 3 * s.1) hx.1
      obtain ⟨Y, hY, hYeq⟩ := shifted_cross_local_version p D hD hQ hc P h hh (F s)
        (hF s).measurable (G s) (hdec s).1 (hdec s).2 (latPt s.1 u)
        (by linarith [s.2] : s.1 < 2 * s.1) (Uo u) hsh
      refine ⟨(fun ω => restrictTo (Uo u) (F s ω)) ⁻¹' {v | Y v < t}, ?_, ?_⟩
      · have hmeas : MeasurableSet[MeasurableSpace.comap
            (fun ω => restrictTo (Uo u) (F s ω)) inferInstance]
            ((fun ω => restrictTo (Uo u) (F s ω)) ⁻¹' {v | Y v < t}) :=
          ⟨{v | Y v < t}, measurableSet_lt hY measurable_const, rfl⟩
        exact fine_restrictTo_le_noise (hF s) hR (Uo u) _ hmeas
      · simp only [E, hu, ↓reduceIte]
        filter_upwards [hYeq] with ω hω
        change (cross (D (F s ω)).toExtMetric (latPt s.1 u) s.1 (2 * s.1) < t) =
          (Y (restrictTo (Uo u) (F s ω)) < t)
        rw [hω]
    · refine ⟨∅, @MeasurableSet.empty _ (wnsSigma P W (foot u) s.1), ?_⟩
      simp only [E, hu, ↓reduceIte]
      rfl
  intro S hS
  have hdisj : Pairwise (fun i j : S => Disjoint (foot i.1) (foot j.1)) := by
    intro i j hij
    exact disjoint_fine_footprints s.2 hR₀
      (hS i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h)))
  have hprod := fine_local_events_product (b := s) hW (fun i : S => foot i.1) hdisj
    (fun i : S => E i.1) Finset.univ (fun i _ => hE i.1)
  have he : (⋂ x ∈ S, E x) = ⋂ i ∈ (Finset.univ : Finset S), E i.1 := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_univ, true_implies, Subtype.forall]
  change P (⋂ x ∈ S, E x) ≤ ∏ x ∈ S, P (E x)
  rw [he, hprod, ← Finset.prod_coe_sort S (fun x => P (E x))]

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.shifted_cross_local_version
#print axioms PositiveQMetric.S13.fine_restrictTo_le_noise
#print axioms PositiveQMetric.S13.fine_labels_productBound
