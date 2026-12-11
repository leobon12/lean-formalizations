import LBMHigherDim.DMS.Lateral.LGF
import LBMHigherDim.Cone.TheoremC
import GMCTilings.Cone.ConeLaw
import Mathlib

/-!
# The law of the cone determines the predicate (blueprint L5B, Lemma L5B.20 (d), (e))

* `zeroAvgSet d = E ∩ {g : g_q(0) = 0 for every rational q > 0}`: Borel; on it `g^{(n)}_r(0) → 0` for EVERY `r > 0`
  (`tendsto_zero_of_mem_zeroAvgSet`, by continuity of `r ↦ g_r(0)` on `E`); `sphericalLaw d` gives it full measure
  (`ae_mem_zeroAvgSet_sphericalLaw`, from Lemma L5B.20(c) for the normalized LGF). The pointwise clause "for every `r > 0`" is
  not a Borel condition as it stands; the rational form is (blueprint L5B, notes, Pitfalls (Round 3)).
* **`coneLaw_regularFieldSet_aux`** (Lemma L5B.20(d)): `μ_{d,β,κ}(Eᶜ) = 0`.
* **`isAlphaQuantumCone_of_map_eq_aux`** (Lemma L5B.20(e)): a measurable `h` with `Law(h) = μ_{d,β,κ}` satisfies
  `IsAlphaQuantumCone d β κ h P` (every `d ≥ 2`): GMCTilings' existence proof (`Cone.exists_isAlphaQuantumCone'`) run on the law,
  with the a.e.-measurability supplied by the Borel set `E`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LBMHigherDim.DMS.Lateral

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `E₀ = E ∩ {g : g_q(0) = 0 for every rational q > 0}`. -/
def zeroAvgSet (d : ℕ) : Set (DistRd d) :=
  regularFieldSet d ∩ {g | ∀ q : ℚ, 0 < q → sphereAvg g q 0 = 0}

theorem measurableSet_zeroAvgSet : MeasurableSet (zeroAvgSet d) := by
  refine measurableSet_regularFieldSet.inter ?_
  have e : {g : DistRd d | ∀ q : ℚ, 0 < q → sphereAvg g q 0 = 0} =
      ⋂ q : ℚ, {g : DistRd d | 0 < q → sphereAvg g q 0 = 0} := by
    ext g; simp only [mem_ofPred_eq, mem_iInter]
  rw [e]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : (0 : ℚ) < q
  · simp only [hq, true_implies]
    exact measurableSet_eq_fun (measurable_sphereAvg_left _ 0) measurable_const
  · simp only [hq, false_implies, ofPred_true]
    exact MeasurableSet.univ

/-- On `E₀`, `g_r(0) = 0` for every `r > 0` (continuity of `r ↦ g_r(0)` on `E`). -/
theorem sphereAvg_eq_zero_of_mem_zeroAvgSet {g : DistRd d} (hg : g ∈ zeroAvgSet d) {r : ℝ} (hr : 0 < r) :
    sphereAvg g r 0 = 0 := by
  obtain ⟨ε, hε0, hεr⟩ := exists_rat_btwn hr
  have hε0' : (0 : ℚ) < ε := by exact_mod_cast hε0
  have hc : Continuous fun t : ℝ => sphereAvg g (max (ε : ℝ) t) 0 :=
    (continuousOn_sphereAvg_of_mem hg.1).comp_continuous (by fun_prop) fun t =>
      mem_Ioi.2 (lt_of_lt_of_le hε0 (le_max_left _ _))
  have hall : ∀ t : ℝ, sphereAvg g (max (ε : ℝ) t) 0 = 0 := fun t =>
    Rat.denseRange_cast.induction_on (p := fun t => sphereAvg g (max (ε : ℝ) t) 0 = 0) t
      (isClosed_eq hc continuous_const) fun q => by
        have := hg.2 (max ε q) (lt_of_lt_of_le hε0' (le_max_left _ _))
        rwa [Rat.cast_max] at this
  have := hall r
  rwa [max_eq_right hεr.le] at this

/-- On `E₀`, the mollified sphere averages at `0` tend to `0` at every radius. -/
theorem tendsto_zero_of_mem_zeroAvgSet {g : DistRd d} (hg : g ∈ zeroAvgSet d) {r : ℝ} (hr : 0 < r) :
    Tendsto (sphereAvgSeq g r 0) atTop (𝓝 0) := by
  have h := tendsto_of_mem_regularFieldSet hg.1 hr
  rw [sphereAvg_eq_zero_of_mem_zeroAvgSet hg hr] at h
  simpa only [copy_sphereAvgSeq_apply] using h

/-- `sphericalLaw d` gives full measure to `E₀`. -/
theorem ae_mem_zeroAvgSet_sphericalLaw (hd : 2 ≤ d) : ∀ᵐ s ∂(sphericalLaw d), s ∈ zeroAvgSet d := by
  have := Cone.isProbabilityMeasure_normLGFLaw hd
  have hm : AEMeasurable (sphericalPart (d := d)) (normLGFLaw d) := Cone.measurable_sphericalPart.aemeasurable
  show ∀ᵐ s ∂((normLGFLaw d).map sphericalPart), s ∈ zeroAvgSet d
  refine (ae_map_iff hm measurableSet_zeroAvgSet).2 ?_
  have H := ae_mem_regularFieldSet_aux hd (Cone.isWholeSpaceLGF_normLGFLaw hd)
  filter_upwards [H] with f hf
  exact ⟨hf.2.1, fun q hq => hf.2.2 q (by exact_mod_cast hq)⟩

/-- The good event of the product law `P⋆_{d,κ} ⊗ Sph_d`. -/
theorem ae_good_coneProd (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ p ∂((coneRadialLaw d κ).prod (sphericalLaw d)), Cone.IsSublinear p.1 ∧ p.2 ∈ zeroAvgSet d := by
  have hA := radialInput_lgfRadialLaw' hd
  have := hA.isProbabilityMeasure_coneRadialLaw hκ
  have := Cone.isProbabilityMeasure_sphericalLaw hd
  have h1 : ∀ᵐ p ∂((coneRadialLaw d κ).prod (sphericalLaw d)), Cone.IsSublinear p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (hA.ae_sublinear_coneRadialLaw hκ)
  have h2 : ∀ᵐ p ∂((coneRadialLaw d κ).prod (sphericalLaw d)), p.2 ∈ zeroAvgSet d :=
    Measure.quasiMeasurePreserving_snd.ae (ae_mem_zeroAvgSet_sphericalLaw hd)
  filter_upwards [h1, h2] with p hp1 hp2 using ⟨hp1, hp2⟩

/-- **Lemma L5B.20(d)**: the law of Definition 2.11's cone gives full measure to `E`. -/
theorem coneLaw_regularFieldSet_aux (hd : 2 ≤ d) (β : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ((coneRadialLaw d κ).prod (sphericalLaw d)).map (Copy.coneMap β) (regularFieldSet d)ᶜ = 0 := by
  have hd1 : 1 ≤ d := by omega
  rw [Measure.map_apply (Copy.measurable_coneMap β) measurableSet_regularFieldSet.compl]
  have hgood : ∀ᵐ p ∂((coneRadialLaw d κ).prod (sphericalLaw d)), Copy.coneMap β p ∈ regularFieldSet d := by
    filter_upwards [ae_good_coneProd hd hκ] with p ⟨hp1, hp2⟩
    exact (radialDist_add_mem_regularFieldSet_aux hd1 β hp1 hp2.1).1
  exact ae_iff.1 hgood

/-- On the good event, `T(𝖵^β[S] + s) = S` and `sphericalPart (𝖵^β[S] + s) = s`. -/
theorem coneMap_split {β : ℝ} {T : DistRd d → C(ℝ, ℝ)} (hTe : ∀ g ∈ regularFieldSet d, T g = conePath β g)
    (hd : 1 ≤ d) {p : C(ℝ, ℝ) × DistRd d} (hp1 : Cone.IsSublinear p.1) (hp2 : p.2 ∈ zeroAvgSet d) :
    (T (Copy.coneMap β p), sphericalPart (Copy.coneMap β p)) = p := by
  have hg0 : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq p.2 r 0) atTop (𝓝 0) := fun r hr =>
    tendsto_zero_of_mem_zeroAvgSet hp2 hr
  have hmem : Copy.coneMap β p ∈ regularFieldSet d := (radialDist_add_mem_regularFieldSet_aux hd β hp1 hp2.1).1
  have e : Copy.coneMap β p = Cone.radialDist β p.1 + p.2 := rfl
  rw [hTe _ hmem, e, Cone.conePath_radialDist_add hd hp1 hg0, Cone.sphericalPart_radialDist_add hd hp1 hg0]

/-- **Lemma L5B.20(e)** (law ⇒ predicate; every `d ≥ 2`). -/
theorem isAlphaQuantumCone_of_map_eq_aux (hd : 2 ≤ d) (β : ℝ) {κ : ℝ} (hκ : 0 < κ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hm : Measurable h)
    (hlaw : P.map h = ((coneRadialLaw d κ).prod (sphericalLaw d)).map (Copy.coneMap β)) :
    IsAlphaQuantumCone d β κ h P := by
  have hd1 : 1 ≤ d := by omega
  have hA := radialInput_lgfRadialLaw' hd
  have := hA.isProbabilityMeasure_coneRadialLaw hκ
  have := Cone.isProbabilityMeasure_sphericalLaw hd
  set μ0 := (coneRadialLaw d κ).prod (sphericalLaw d) with hμ0
  -- a.s. `h ∈ E`
  have hE : ∀ᵐ ω ∂P, h ω ∈ regularFieldSet d := by
    have h1 : ∀ᵐ g ∂(P.map h), g ∈ regularFieldSet d := by
      rw [hlaw]
      exact mem_ae_iff.2 (coneLaw_regularFieldSet_aux hd β hκ)
    exact (ae_map_iff hm.aemeasurable measurableSet_regularFieldSet).1 h1
  obtain ⟨T, hT, hTe⟩ := exists_measurable_conePath_of_regular (d := d) β
  have hS : Measurable (sphericalPart (d := d)) := Cone.measurable_sphericalPart
  have hcone : (fun ω => conePath β (h ω)) =ᵐ[P] fun ω => T (h ω) := by
    filter_upwards [hE] with ω hω
    exact (hTe _ hω).symm
  have hΦ : Measurable fun g : DistRd d => (T g, sphericalPart g) := hT.prodMk hS
  -- the joint law of `(conePath β h, sphericalPart h)`
  have hsplit : ((fun g : DistRd d => (T g, sphericalPart g)) ∘ Copy.coneMap β) =ᵐ[μ0] id := by
    filter_upwards [ae_good_coneProd hd hκ] with p ⟨hp1, hp2⟩
    exact coneMap_split hTe hd1 hp1 hp2
  have hpairAE : (fun ω => (conePath β (h ω), sphericalPart (h ω))) =ᵐ[P]
      (fun g : DistRd d => (T g, sphericalPart g)) ∘ h := by
    filter_upwards [hcone] with ω hω
    simp only [Function.comp_apply, hω]
  have hpair : P.map (fun ω => (conePath β (h ω), sphericalPart (h ω))) = μ0 := by
    rw [Measure.map_congr hpairAE, ← Measure.map_map hΦ hm, hlaw, Measure.map_map hΦ (Copy.measurable_coneMap β)]
    rw [Measure.map_congr hsplit, Measure.map_id]
  have hconeM : AEMeasurable (fun ω => conePath β (h ω)) P := ⟨_, hT.comp hm, hcone⟩
  have hsphM : AEMeasurable (fun ω => sphericalPart (h ω)) P := (hS.comp hm).aemeasurable
  have hrad : P.map (fun ω => conePath β (h ω)) = coneRadialLaw d κ := by
    have e : (fun ω => conePath β (h ω)) = Prod.fst ∘ fun ω => (conePath β (h ω), sphericalPart (h ω)) := rfl
    rw [e, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hconeM.prodMk hsphM), hpair, hμ0,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hsph : P.map (fun ω => sphericalPart (h ω)) = sphericalLaw d := by
    have e : (fun ω => sphericalPart (h ω)) = Prod.snd ∘ fun ω => (conePath β (h ω), sphericalPart (h ω)) := rfl
    rw [e, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hconeM.prodMk hsphM), hpair, hμ0,
      Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨hm, ?_, hrad, hsph, ?_⟩
  · filter_upwards [hE] with ω hω
    exact continuous_radialProfile_of_mem hω
  · rw [indepFun_iff_map_prod_eq_prod_map_map hconeM hsphM, hpair, hrad, hsph]

end LBMHigherDim.DMS.Lateral
