import ChargeContinuity.B3Det

/-!
# `StB3`, part 2: the measurable model of "open"

`Opn A N₀ N G`: at most `1/10` of the mass of `N₀` is outside of `{z ∈ A : N_e{z' : (z,z') ∈ G} ≤ 1/10 for all e}`. For the normalized chaos in the balls of a site and `G` the set of the dear pairs this is "open" (`openSite_iff`).

* `measurableSet_opn`: if the measures `N₀(ω)`, `N_e(ω)` and the set `G ⊆ Ω × X × X` are measurable for a `σ`-algebra, then so is the event (Fubini for kernels).
* `measure_not_opn_le`: Markov twice: `P(not Opn) ≤ 100 Σ_e E (N₀ ⊗ N_e)(G)`.
* `measurableSet_dearC`: the dear pairs are a measurable set for a countable family of random codes `LSC(F × F)`.
* `measurable_cond`: the normalized restriction is a measurable function of the measure.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist LSCOn)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B3
open Skel

section Model
variable {X ι : Type*} [MeasurableSpace X]

/-- the good points for the measures `N e` and the dear pairs `G` -/
def gd (A : Set X) (N : ι → Measure X) (G : Set (X × X)) : Set X := {z | z ∈ A ∧ ∀ e, N e {z' | (z, z') ∈ G} ≤ 1 / 10}

/-- at most `1/10` of the mass of `N₀` is not good -/
def Opn (A : Set X) (N₀ : Measure X) (N : ι → Measure X) (G : Set (X × X)) : Prop := N₀ (gd A N G)ᶜ ≤ 1 / 10

variable {Ω : Type*} [MeasurableSpace Ω] {N₀ : Ω → Measure X} {N : ι → Ω → Measure X} {G : Set (Ω × X × X)} {A : Set X}

/-- a random measure of mass at most `1` as a finite kernel -/
theorem measurable_slice {N : Ω → Measure X} (h : Measurable N) (h1 : ∀ ω, N ω univ ≤ 1) (hG : MeasurableSet G) : Measurable fun q : Ω × X => N q.1 {z' | (q.1, q.2, z') ∈ G} := by
  let κ : Kernel Ω X := ⟨N, h⟩
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, h1⟩⟩
  have hG' : MeasurableSet {q : (Ω × X) × X | (q.1.1, q.1.2, q.2) ∈ G} := hG.preimage (by fun_prop : Measurable fun q : (Ω × X) × X => (q.1.1, q.1.2, q.2))
  exact Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst) hG'

theorem measurable_mass {N : Ω → Measure X} (h : Measurable N) (h1 : ∀ ω, N ω univ ≤ 1) {B : Set (Ω × X)} (hB : MeasurableSet B) : Measurable fun ω => N ω {z | (ω, z) ∈ B} := by
  let κ : Kernel Ω X := ⟨N, h⟩
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, h1⟩⟩
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) hB

variable [Countable ι] (h0 : Measurable N₀) (h0' : ∀ ω, N₀ ω univ ≤ 1) (hN : ∀ e, Measurable (N e)) (hN' : ∀ e ω, N e ω univ ≤ 1) (hG : MeasurableSet G) (hA : MeasurableSet A)

include hN hN' hG hA in
theorem measurableSet_gd : MeasurableSet {q : Ω × X | q.2 ∈ gd A (fun e => N e q.1) {p | (q.1, p) ∈ G}} := by
  have h : ∀ e, MeasurableSet {q : Ω × X | N e q.1 {z' | (q.1, q.2, z') ∈ G} ≤ 1 / 10} := fun e => measurableSet_le (measurable_slice (hN e) (hN' e) hG) measurable_const
  have e1 : {q : Ω × X | q.2 ∈ gd A (fun e => N e q.1) {p | (q.1, p) ∈ G}} = Prod.snd ⁻¹' A ∩ ⋂ e, {q : Ω × X | N e q.1 {z' | (q.1, q.2, z') ∈ G} ≤ 1 / 10} := by
    ext q; simp [gd]
  rw [e1]; exact (hA.preimage measurable_snd).inter (MeasurableSet.iInter h)

include h0 h0' hN hN' hG hA in
/-- **"Open" is measurable.** -/
theorem measurableSet_opn : MeasurableSet {ω | Opn A (N₀ ω) (fun e => N e ω) {p | (ω, p) ∈ G}} :=
  measurableSet_le (measurable_mass h0 h0' (measurableSet_gd hN hN' hG hA).compl) measurable_const

end Model

section Markov
variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {N₀ : Ω → Measure X} {N : ι → Ω → Measure X} {G : Set (Ω × X × X)} {A : Set X}

theorem inv_ten : ((1 : ℝ≥0∞) / 10)⁻¹ = 10 := by rw [one_div, inv_inv]

/-- **Markov's inequality, twice.** -/
theorem measure_not_opn_le (P : Measure Ω) (h0 : Measurable N₀) (h0' : ∀ ω, N₀ ω univ ≤ 1) (hN : ∀ e, Measurable (N e)) (hN' : ∀ e ω, N e ω univ ≤ 1) (hG : MeasurableSet G) (hA : ∀ ω, N₀ ω Aᶜ = 0) :
    P {ω | ¬ Opn A (N₀ ω) (fun e => N e ω) {p | (ω, p) ∈ G}} ≤ 100 * ∑ e, ∫⁻ ω, ((N₀ ω).prod (N e ω)) {p | (ω, p) ∈ G} ∂P := by
  have f0 : ∀ ω, IsFiniteMeasure (N₀ ω) := fun ω => ⟨(h0' ω).trans_lt ENNReal.one_lt_top⟩
  have fN : ∀ e ω, IsFiniteMeasure (N e ω) := fun e ω => ⟨(hN' e ω).trans_lt ENNReal.one_lt_top⟩
  have hGω : ∀ ω, MeasurableSet {p : X × X | (ω, p) ∈ G} := fun ω => hG.preimage measurable_prodMk_left
  let J : ι → Ω → ℝ≥0∞ := fun e ω => ((N₀ ω).prod (N e ω)) {p | (ω, p) ∈ G}
  have hJ : ∀ e ω, J e ω = ∫⁻ z, N e ω {z' | (ω, z, z') ∈ G} ∂(N₀ ω) := fun e ω => Measure.prod_apply (hGω ω)
  have hJm : ∀ e, Measurable (J e) := fun e => by
    let κ : Kernel Ω X := ⟨N₀, h0⟩
    have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, h0'⟩⟩
    have h1 := (measurable_slice (hN e) (hN' e) hG).lintegral_kernel_prod_right' (κ := κ)
    simp only [funext (hJ e)]; exact h1
  have key : ∀ ω, N₀ ω (gd A (fun e => N e ω) {p | (ω, p) ∈ G})ᶜ ≤ ∑ e, 10 * J e ω := fun ω => by
    have hsub : (gd A (fun e => N e ω) {p | (ω, p) ∈ G})ᶜ ⊆ Aᶜ ∪ ⋃ e, {z | 1 / 10 ≤ N e ω {z' | (ω, z, z') ∈ G}} := fun z hz => by
      by_cases hzA : z ∈ A
      · right
        have h1 : ¬ ∀ e, N e ω {z' | (z, z') ∈ {p : X × X | (ω, p) ∈ G}} ≤ 1 / 10 := fun h => hz ⟨hzA, h⟩
        push Not at h1
        obtain ⟨e, he⟩ := h1
        exact mem_iUnion.2 ⟨e, he.le⟩
      · exact Or.inl hzA
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hA ω, zero_add]
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    have hm : Measurable fun z => N e ω {z' | (ω, z, z') ∈ G} := (measurable_slice (hN e) (hN' e) hG).comp measurable_prodMk_left
    refine (meas_ge_le_lintegral_div hm.aemeasurable (by simp) (by simp)).trans (le_of_eq ?_)
    rw [hJ, ENNReal.div_eq_inv_mul, inv_ten]
  have hSm : Measurable fun ω => ∑ e, 10 * J e ω := Finset.measurable_sum _ fun e _ => (hJm e).const_mul _
  calc P {ω | ¬ Opn A (N₀ ω) (fun e => N e ω) {p | (ω, p) ∈ G}} ≤ P {ω | 1 / 10 ≤ ∑ e, 10 * J e ω} := measure_mono fun ω (hω : ¬ _ ≤ _) => (not_le.1 hω).le.trans (key ω)
    _ ≤ (∫⁻ ω, ∑ e, 10 * J e ω ∂P) / (1 / 10) := meas_ge_le_lintegral_div hSm.aemeasurable (by simp) (by simp)
    _ = _ := by
      rw [lintegral_finsetSum _ fun e _ => (hJm e).const_mul _, ENNReal.div_eq_inv_mul, inv_ten]
      simp only [lintegral_const_mul _ (hJm _)]
      rw [← Finset.mul_sum, ← mul_assoc]; norm_num [J]

end Markov

/-! ### The normalized restriction -/

theorem cond_univ_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : Set X) : (μ[|A]) univ ≤ 1 := by
  rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

theorem measurable_cond {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {A : Set X} (hA : MeasurableSet A) {μ : Ω → Measure X} (h : Measurable μ) : Measurable fun ω => (μ ω)[|A] := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have e : ∀ ω, (μ ω)[|A] B = (μ ω A)⁻¹ * μ ω (B ∩ A) := fun ω => by rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul]
  simp only [e]
  exact ((Measure.measurable_coe hA).comp h).inv.mul ((Measure.measurable_coe (hB.inter hA)).comp h)

/-- the normalized restriction to `A` depends on the restriction to `A` only -/
theorem cond_restrict {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : Set X) : (μ.restrict A)[|A] = μ[|A] := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.restrict_apply_self, Measure.restrict_restrict_of_subset Subset.rfl]

theorem cond_compl {X : Type*} [MeasurableSpace X] (μ : Measure X) {A : Set X} (hA : MeasurableSet A) : (μ[|A]) Aᶜ = 0 := by
  rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply hA.compl, compl_inter_self, measure_empty, smul_zero]

/-! ### The dear pairs from the codes -/

variable {d : ℕ}

open Classical in
/-- the value of a code on `F × F` at a pair of points of the space; `∞` off `F × F` -/
def evc (F : Closeds (Space d)) (φ : LSCOn F) (p : Space d × Space d) : ℝ≥0∞ := if h : p.1 ∈ F ∧ p.2 ∈ F then φ (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else ∞

open Classical in
theorem measurable_evc (F : Closeds (Space d)) : Measurable fun q : LSCOn F × Space d × Space d => evc F q.1 q.2 := by
  have hs : MeasurableSet {q : LSCOn F × Space d × Space d | q.2.1 ∈ F ∧ q.2.2 ∈ F} :=
    (F.isClosed.measurableSet.preimage measurable_snd.fst).inter (F.isClosed.measurableSet.preimage measurable_snd.snd)
  refine Measurable.dite (f := fun q => q.1.1 (⟨q.1.2.1, q.2.1⟩, ⟨q.1.2.2, q.2.2⟩)) (g := fun _ => ∞) ?_ measurable_const hs
  refine (Lem.measurable_codeAt F).comp ((measurable_fst.comp measurable_subtype_coe).prodMk (Measurable.prodMk ?_ ?_))
  · exact Measurable.subtype_mk (measurable_subtype_coe.snd.fst)
  · exact Measurable.subtype_mk (measurable_subtype_coe.snd.snd)

/-- the code of a regular metric has the values of the internal distance, at all pairs of points -/
theorem evc_code {F : Closeds (Space d)} {E : ExtMetric (Space d)} {φ : LSCOn F} (h : ∀ x y : F, φ (x, y) = intDist E F x y) (p : Space d × Space d) : evc F φ p = intDist E F p.1 p.2 := by
  unfold evc
  split_ifs with h1
  · exact h _ _
  · by_contra h2
    exact h1 (Tkt.mem_of_intDist_lt_top (lt_top_iff_ne_top.2 fun h3 => h2 h3.symm))

/-- the dear pairs of a countable family of codes, with factors `c t` -/
def dearC {τ : Type*} (F : Closeds (Space d)) (c : τ → ℝ≥0∞) (R : ℝ≥0∞) (φ : τ → LSCOn F) : Set (Space d × Space d) := {p | ∃ t, R < c t * evc F (φ t) p}

theorem measurableSet_dearC {τ Ω : Type*} [Countable τ] [MeasurableSpace Ω] (F : Closeds (Space d)) (c : τ → ℝ≥0∞) (R : ℝ≥0∞) {φ : Ω → τ → LSCOn F} (h : Measurable φ) :
    MeasurableSet {q : Ω × Space d × Space d | q.2 ∈ dearC F c R (φ q.1)} := by
  have h1 : ∀ t, Measurable fun q : Ω × Space d × Space d => c t * evc F (φ q.1 t) q.2 := fun t =>
    ((measurable_evc F).comp (((measurable_pi_apply t).comp (h.comp measurable_fst)).prodMk measurable_snd)).const_mul _
  have e : {q : Ω × Space d × Space d | q.2 ∈ dearC F c R (φ q.1)} = ⋃ t, {q | R < c t * evc F (φ q.1 t) q.2} := by ext q; simp [dearC]
  rw [e]; exact MeasurableSet.iUnion fun t => measurableSet_lt measurable_const (h1 t)

end ChargeContinuity.B3
