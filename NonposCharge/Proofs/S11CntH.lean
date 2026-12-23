import NonposCharge.Proofs.S11CntG
import NonposCharge.Proofs.S11Win

/-!
# Proposition 11.17 (`prop:count`), part B3: the environments with bad contracts

`env_bad`: there are `M` and a Borel set `𝔅` of environments of small measure such that for `ω ∉ 𝔅` the probability under `P_ω` that some `(D^g,E^g)`, `g ∈ 𝔹_a`, is not `M`-contracted is at most `p₁`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Den NonposCharge.Proofs.Con

/-- Borel sets which are left eventually by almost every point have small measure. -/
theorem exists_small {X : Type*} [MeasurableSpace X] {Q : Measure X} [IsProbabilityMeasure Q] {S : ℕ → Set X} (hS : ∀ n, MeasurableSet (S n))
    (h : ∀ᵐ x ∂Q, ∃ n₀, ∀ n, n₀ ≤ n → x ∉ S n) {η : ℝ} (hη : 0 < η) : ∃ n, Q (S n) ≤ ENNReal.ofReal η := by
  let U : ℕ → Set X := fun n => ⋃ k, S (n + k)
  have hU : Antitone U := fun n m hnm => iUnion_subset fun k => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [add_assoc]; exact subset_iUnion (fun i => S (n + i)) (j + k)
  have h1 := tendsto_measure_iInter_atTop (μ := Q) (s := U) (fun n => (MeasurableSet.iUnion fun k => hS _).nullMeasurableSet) hU ⟨0, measure_ne_top _ _⟩
  have h2 : Q (⋂ n, U n) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (h.mono fun x ⟨n₀, hx⟩ hx' => ?_)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hx' n₀)
    exact hx _ (Nat.le_add_right _ _) hk
  rw [h2] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  exact ⟨n, (measure_mono (subset_iUnion (fun i => S (n + i)) 0)).trans hn.le⟩

variable {d : ℕ}

/-- The internal metrics in `𝐀` of the pair of a triple. -/
def prA (p : Triple d) : FamA d := annPair p.2.1 p.2.2

theorem measurable_prA : Measurable (prA : Triple d → FamA d) :=
  measurable_pi_iff.2 fun F => (((measurable_pi_apply F.1).comp measurable_fam).comp (measurable_fst.comp measurable_snd)).prodMk
    (((measurable_pi_apply F.1).comp measurable_fam).comp (measurable_snd.comp measurable_snd))

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} [MeasurableSpace O] {A : ScaleData d O} {Pi : Measure O}

/-- Lemma 11.3(b) for `b = 0`. -/
theorem cert_zero (hd : 3 ≤ d) (hξ : 0 < ξ) (hA : IsScaleFamily K ξ A) {p₀ : ℝ} (hp₀ : 0 < p₀) : ∃ L : ℕ, ∀ ω ∈ Win.goodO A, ∀ V : A.Field K ω,
    A.law ω {p | ¬ Certified ξ (charge K ξ) L ⊤ (V.1.levels p) p.2.1 p.2.2} ≤ ENNReal.ofReal p₀ := by
  obtain ⟨L, hL⟩ := Win.part_b hd hξ hA hp₀
  refine ⟨L, fun ω hω V => le_trans ?_ ((le_windowLaw_zero hA V _).trans (hL ω hω V 0))⟩
  refine measure_mono_ae ?_
  filter_upwards [hA.regular ω] with p hp h hc
  refine h ?_
  have e1 : V.winEta ((0 : C(Space d, ℝ)), p) = V.1.levels p := funext fun l => funext fun x => zero_add _
  have e2 : V.winD ξ ((0 : C(Space d, ℝ)), p) = p.2.1 := tilt_zero ξ hp.1
  have e3 : V.winE ξ ((0 : C(Space d, ℝ)), p) = p.2.2 := tilt_zero ξ hp.2
  rwa [e1, e2, e3] at hc

theorem env_bad (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hS : IsScaleSystem K ξ A Pi) (hN : IsNormalized A Pi) (hne : IsUnequal A Pi) {b₀ : ℕ} (hb₀ : IsBaseShift K b₀)
    {v : ℕ → TestNoise d} (hv : IsProfileList K ξ b₀ v) {L₁ L : ℕ} {a AP ell0 ε₀ : ℝ} (hL₁ : 1 ≤ L₁) (ha : 1 ≤ a) (hAP : 1 ≤ AP) (hL : IsStableLevel d ξ (charge K ξ) L₁ a L)
    (hell : IsCrossConst d ξ (charge K ξ) L ell0) (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) {p₁ : ℝ} (hp₁ : 0 < p₁)
    (hcert : ∀ ω ∈ Win.goodO A, ∀ V : A.Field K ω, A.law ω {p | ¬ Certified ξ (charge K ξ) L₁ ⊤ (V.1.levels p) p.2.1 p.2.2} ≤ ENNReal.ofReal (p₁ / 2)) {η : ℝ} (hη : 0 < η) :
    ∃ (M : ℕ) (Bd : Set O), 2 ≤ M ∧ MeasurableSet Bd ∧ Pi Bd ≤ ENNReal.ofReal η ∧ ∀ ω, ω ∉ Bd → A.law ω {p | NC K ξ v AP ell0 ε₀ M a p.2.1 p.2.2} ≤ ENNReal.ofReal p₁ := by
  have hA := hS.toIsScaleFamily
  have := hS.probability
  have := hS.borel
  have hP : ∀ ω, IsProbabilityMeasure (A.law ω) := fun ω => hA.isProbabilityMeasure ω
  have hvb : ∀ i, NonposCharge.IsBump ((v i).T K) := fun i => by
    obtain ⟨_, _, _, _, _, _, -, h⟩ := hv.2 i
    exact h.bump
  choose S hSu hSi using fun n : ℕ => exists_ncSet (d := d) (K := K) (v := v) (AP := AP) (ℓ₀ := ell0) (ε₀ := ε₀) (by omega) hξ.le hvb hε₀.1 (M := n + 2) (Nat.le_add_left 2 n) (a := a) (by linarith)
  let μ : Measure (Triple d) := Pi.bind A.law
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_bind hS.measurable_law.aemeasurable (Eventually.of_forall hP)
  have := Measure.isFiniteMeasure_map μ prA
  choose H hH1 hH2 hH3 using fun n => (hSu n (μ.map prA)).exists_measurable_superset_ae_eq
  have hnull : ∀ᵐ ω ∂Pi, ∀ n, A.law ω (prA ⁻¹' H n) = A.law ω (prA ⁻¹' S n) := by
    refine ae_all_iff.2 fun n => ?_
    have h1 : ∀ᵐ p ∂μ, (prA p ∈ H n) = (prA p ∈ S n) := ae_of_ae_map measurable_prA.aemeasurable (hH3 n)
    refine (Measure.ae_ae_of_ae_bind hS.measurable_law.aemeasurable h1).mono fun ω hω => measure_congr hω
  have hreg : ∀ ω n, A.law ω {p | NC K ξ v AP ell0 ε₀ (n + 2) a p.2.1 p.2.2} = A.law ω (prA ⁻¹' S n) := fun ω n =>
    measure_congr ((hA.regular ω).mono fun p hp => propext (hSi n _ _ hp.1 hp.2).symm)
  have hmeas : ∀ n, MeasurableSet {ω | ENNReal.ofReal p₁ < A.law ω (prA ⁻¹' H n)} := fun n =>
    measurableSet_lt measurable_const ((Measure.measurable_coe (measurable_prA (hH2 n))).comp hS.measurable_law)
  have hev : ∀ᵐ ω ∂Pi, ∃ n₀, ∀ n, n₀ ≤ n → ω ∉ {ω | ENNReal.ofReal p₁ < A.law ω (prA ⁻¹' H n)} := by
    filter_upwards [hnull, Win.goodO_mem hS hN, uniform_contract hd hξ hq hS hN hne hb₀ hv hL₁ ha hAP hL hell hε₀] with ω h1 h2 h3
    obtain ⟨V⟩ := hA.nonempty_field ω
    have hanti : Antitone fun n => {p : Triple d | NC K ξ v AP ell0 ε₀ (n + 2) a p.2.1 p.2.2} := fun n m hnm p hp => nc_anti (by omega) (by omega) hp
    have hnm : ∀ n, NullMeasurableSet {p : Triple d | NC K ξ v AP ell0 ε₀ (n + 2) a p.2.1 p.2.2} (A.law ω) := fun n => by
      refine (Win.um_preimage measurable_prA (fun ν _ => hSu n ν) (A.law ω)).congr ?_
      exact (hA.regular ω).mono fun p hp => propext (hSi n _ _ hp.1 hp.2)
    have h4 := tendsto_measure_iInter_atTop hnm hanti ⟨0, measure_ne_top _ _⟩
    have h5 : A.law ω (⋂ n, {p : Triple d | NC K ξ v AP ell0 ε₀ (n + 2) a p.2.1 p.2.2}) ≤ ENNReal.ofReal (p₁ / 2) := by
      refine le_trans (measure_mono_ae ?_) (hcert ω h2 V)
      filter_upwards [h3 V] with p hp hp' hc
      obtain ⟨M, hM, hM'⟩ := hp hc
      obtain ⟨g, hg, hg'⟩ := mem_iInter.1 hp' M
      exact hg' (contracted_mono hM (by omega) (hM' g hg))
    have h6 : ENNReal.ofReal (p₁ / 2) < ENNReal.ofReal p₁ := (ENNReal.ofReal_lt_ofReal_iff hp₁).2 (by linarith)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h4.eventually (gt_mem_nhds (h5.trans_lt h6)))
    refine ⟨n₀, fun n hn hn' => ?_⟩
    have h7 := hn₀ n hn
    simp only [Function.comp, hreg, ← h1] at h7
    exact absurd hn' (not_lt.2 h7.le)
  obtain ⟨n, hn⟩ := exists_small hmeas hev hη
  refine ⟨n + 2, _, Nat.le_add_left _ _, hmeas n, hn, fun ω hω => ?_⟩
  rw [hreg]
  exact (measure_mono (preimage_mono (hH1 n))).trans (not_lt.1 hω)

end NonposCharge.Proofs.Cnt
