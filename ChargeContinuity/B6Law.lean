import ChargeContinuity.B6Chain

/-!
# `StB6`, part 3: almost surely finite edge costs have quantiles which do not depend on the noise

Definition (up) speaks of all noises at once. The mass which an edge law gives to costs `> n` is the integral of ONE Borel function `farMass` of the record `Noi.all S`, whose law is the same for all noises (`Noi.map_all_eq`).
* `cha β k a`: the chaos `μ^{(k)}` as a Borel function of the record.
* `exists_quantile`: if the cost is almost surely finite for almost all pairs of samples, then for every `p₁ > 0` some `n` works for all noises.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open HigherDimLFPP.Perc (Zd)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B6

variable {d : ℕ}

/-- `g + H_k` as a function of the record -/
def recH (k : ℕ) (a : Noi.All d) : C(Space d, ℝ) := a.2.2.1 ⟨msh k, msh_pos k⟩

/-- `X` as a function of the record -/
def recX (a : Noi.All d) : Distr d := a.2.2.2 ⟨1, one_pos⟩

theorem measurable_recH (k : ℕ) : Measurable (recH (d := d) k) := (measurable_pi_apply _).comp measurable_snd.snd.fst
theorem measurable_recX : Measurable (recX (d := d)) := (measurable_pi_apply _).comp measurable_snd.snd.snd

/-- the chaos of `-X_k` as a function of the record -/
def cha (β : ℝ) (k : ℕ) (a : Noi.All d) : Measure (Space d) :=
  LBMHigherDim.vagueLim fun n => volume.withDensity fun x => ENNReal.ofReal (Real.exp (-β * (recH (k + n) a x - recH k a x) - β ^ 2 / 2 * (n * Real.log 2)))

theorem measurable_cha (β : ℝ) (k : ℕ) : Measurable (cha (d := d) β k) :=
  CanHi.gen_vagueLim inferInstance (u := fun n x a => recH (k + n) a x - recH k a x) (fun _ _ => (ContinuousMap.continuous _).sub (ContinuousMap.continuous _))
    (fun n x => (ContinuousMap.measurable_iff_eval.1 (measurable_recH (k + n)) x).sub (ContinuousMap.measurable_iff_eval.1 (measurable_recH k) x)) β fun n => β ^ 2 / 2 * (n * Real.log 2)

theorem measurable_cond {A : Set (Space d)} (hA : MeasurableSet A) : Measurable fun μ : Measure (Space d) => μ[|A] := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [cond_apply hA]
  exact (Measure.measurable_coe hA).inv.mul (Measure.measurable_coe (hA.inter hs))

/-- almost every pair of samples is in the two balls -/
theorem ae_mem_prod {μ ν : Measure (Space d)} {A B : Set (Space d)} (hA : MeasurableSet A) (hB : MeasurableSet B) : ∀ᵐ p ∂(μ[|A]).prod (ν[|B]), p.1 ∈ A ∧ p.2 ∈ B :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem hA)).and (Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem hB))

theorem wd_eq_intDist {F : Set (Space d)} {M : LSCMetric (Space d)} (hM : Tkt.Reg M.toExtMetric) {x y : Space d} (hx : x ∈ F) (hy : y ∈ F) : Lem.wd F M 0 (x, y) = intDist M.toExtMetric F x y := by
  have e : (fun x => Real.exp ((0 : C(Space d, ℝ)) x)) = fun _ : Space d => (1 : ℝ) := funext fun _ => Real.exp_zero
  rw [Lem.wd_eq hM 0 hx hy, e, NonposCharge.Proofs.weylMet_one hM]

variable [NeZero d] {K : NoiseKernel d}

theorem recX_all {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ω : Ω) : recX (Noi.all S ω) = S.Hfine ω := Noi.X_one S ω

theorem ae_cha {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (β : ℝ) (k : ℕ) : ∀ᵐ ω ∂P, cha β k (Noi.all S ω) = chaosK S β k ω := by
  have h : ∀ᵐ ω ∂P, ∀ (n : ℕ) (x : Space d), S.H 0 ((k : ℝ) + n) x ω = S.H 0 k x ω + S.H k ((k : ℝ) + n) x ω := by
    rw [ae_all_iff]; intro n
    exact NonposCharge.Proofs.ae_band_add S k.cast_nonneg (CanHi.le_add_nat k n)
  filter_upwards [h] with ω h
  have e : ∀ (j : ℕ) (x : Space d), recH j (Noi.all S ω) x = S.g ω x + S.H 0 j x ω := fun j x => Noi.H_dyadic S j ω x
  have e' : ∀ (n : ℕ) (x : Space d), -β * (recH (k + n) (Noi.all S ω) x - recH k (Noi.all S ω) x) - β ^ 2 / 2 * (n * Real.log 2) = -β * S.H k ((k : ℝ) + n) x ω - β ^ 2 / 2 * (n * Real.log 2) := fun n x => by
    rw [e, e, Nat.cast_add, h n x]; ring
  unfold cha
  simp only [e']
  rfl

/-- the pairs at distance `> n` in `F`; Borel in the record and the points -/
def far (D : Distr d → LSCMetric (Space d)) (F : Set (Space d)) (n : ℕ) : Set (Noi.All d × (Space d × Space d)) := {q | ENNReal.ofReal n < Lem.wd F (D (recX q.1)) 0 q.2}

omit [NeZero d] in
theorem measurableSet_far {D : Distr d → LSCMetric (Space d)} (hD : Measurable D) {F : Set (Space d)} (hF : IsCompact F) (n : ℕ) : MeasurableSet (far D F n) := by
  have h1 : Measurable fun a : Noi.All d => (D (recX a), (0 : C(Space d, ℝ))) := (hD.comp measurable_recX).prodMk measurable_const
  have h2 : Measurable (Prod.map (fun a : Noi.All d => (D (recX a), (0 : C(Space d, ℝ)))) (id : Space d × Space d → Space d × Space d)) := h1.prodMap measurable_id
  have h : MeasurableSet {p : (LSCMetric (Space d) × C(Space d, ℝ)) × (Space d × Space d) | ENNReal.ofReal n < Lem.wd F p.1.1 p.1.2 p.2} := measurableSet_lt measurable_const (Lem.measurable_wd hF)
  exact h2 h

/-- the mass of the far pairs under the product of the normalized chaos in `A` (depth `0`) and in `B` (depth `k`) -/
def farMass (D : Distr d → LSCMetric (Space d)) (F A B : Set (Space d)) (β : ℝ) (k n : ℕ) (a : Noi.All d) : ℝ≥0∞ :=
  (((cha β 0 a)[|A]).prod ((cha β k a)[|B])) (Prod.mk a ⁻¹' far D F n)

theorem measurable_farMass {D : Distr d → LSCMetric (Space d)} (hD : Measurable D) {F A B : Set (Space d)} (hF : IsCompact F) (hA : MeasurableSet A) (hB : MeasurableSet B) (β : ℝ) (k n : ℕ) :
    Measurable (farMass D F A B β k n) := by
  let κ : Kernel (Noi.All d) (Space d) := ⟨fun a => (cha β 0 a)[|A], (measurable_cond hA).comp (measurable_cha β 0)⟩
  let η : Kernel (Noi.All d) (Space d) := ⟨fun a => (cha β k a)[|B], (measurable_cond hB).comp (measurable_cha β k)⟩
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun a => (prob_le_one : ((cha β 0 a)[|A]) univ ≤ 1)⟩⟩
  have : IsFiniteKernel η := ⟨⟨1, ENNReal.one_lt_top, fun a => (prob_le_one : ((cha β k a)[|B]) univ ≤ 1)⟩⟩
  have e : farMass D F A B β k n = fun a => (κ ×ₖ η) a (Prod.mk a ⁻¹' far D F n) := funext fun a => by rw [Kernel.prod_apply]; rfl
  rw [e]; exact Kernel.measurable_kernel_prodMk_left (measurableSet_far hD hF n)

omit [NeZero d] in
theorem farMass_le_one (D : Distr d → LSCMetric (Space d)) (F A B : Set (Space d)) (β : ℝ) (k n : ℕ) (a : Noi.All d) : farMass D F A B β k n a ≤ 1 := by
  refine (measure_mono (subset_univ _)).trans ?_
  rw [Measure.prod_apply .univ]
  simp only [preimage_univ, lintegral_const]
  exact mul_le_one' prob_le_one prob_le_one

/-- **One quantile for all noises.** -/
theorem exists_quantile {t χ : ℝ} {D : Distr d → LSCMetric (Space d)} (hd : 1 ≤ d) (hD : IsMetricAssignment K t χ D) {F A B : Set (Space d)} (hF : IsCompact F) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAF : A ⊆ F) (hBF : B ⊆ F) (β : ℝ) (k : ℕ)
    (h : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∀ᵐ p ∂((chaosK S β 0 ω)[|A]).prod ((chaosK S β k ω)[|B]), intDist (D (S.Hfine ω)).toExtMetric F p.1 p.2 < ∞)
    {p₁ : ℝ} (hp : 0 < p₁) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      ∫⁻ ω, (((chaosK S β 0 ω)[|A]).prod ((chaosK S β k ω)[|B])) {p | ENNReal.ofReal n < intDist (D (S.Hfine ω)).toExtMetric F p.1 p.2} ∂P ≤ ENNReal.ofReal p₁ := by
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := NonposCharge.Setup.exists_probabilitySpace hd K
  have := S₀.isProbabilityMeasure
  have hm := fun n => measurable_farMass hD.measurable hF hA hB β k n
  -- the integral as a function of the law
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℕ),
      ∫⁻ ω, (((chaosK S β 0 ω)[|A]).prod ((chaosK S β k ω)[|B])) {p | ENNReal.ofReal n < intDist (D (S.Hfine ω)).toExtMetric F p.1 p.2} ∂P = ∫⁻ ω, farMass D F A B β k n (Noi.all S₀ ω) ∂P₀ := by
    intro Ω _ P S n
    have := S.isProbabilityMeasure
    rw [← lintegral_map (hm n) (Noi.measurable_all S₀), Noi.map_all_eq S₀ S, lintegral_map (hm n) (Noi.measurable_all S)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_cha S β 0, ae_cha S β k, A7.ae_reg hD P S.Hfine (ST.isAdmissible_X S)] with ω h1 h2 hreg
    rw [farMass, h1, h2]
    refine measure_congr ?_
    filter_upwards [ae_mem_prod (μ := chaosK S β 0 ω) (ν := chaosK S β k ω) hA hB] with p hp
    refine propext (show _ < _ ↔ _ < Lem.wd F (D (recX (Noi.all S ω))) 0 p from ?_)
    rw [recX_all, ← wd_eq_intDist hreg (hAF hp.1) (hBF hp.2)]
  have hlim : Tendsto (fun n => ∫⁻ ω, farMass D F A B β k n (Noi.all S₀ ω) ∂P₀) atTop (𝓝 (∫⁻ _, 0 ∂P₀)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => (hm n).comp (Noi.measurable_all S₀)) (fun n => ae_of_all _ fun ω => farMass_le_one ..) (by simp) ?_
    filter_upwards [ae_cha S₀ β 0, ae_cha S₀ β k, A7.ae_reg hD P₀ S₀.Hfine (ST.isAdmissible_X S₀), h S₀] with ω h1 h2 hreg hfin
    have h3 := tendsto_measure_iInter_atTop (μ := ((cha β 0 (Noi.all S₀ ω))[|A]).prod ((cha β k (Noi.all S₀ ω))[|B])) (s := fun n => Prod.mk (Noi.all S₀ ω) ⁻¹' far D F n)
      (fun n => (measurable_prodMk_left (measurableSet_far hD.measurable hF n)).nullMeasurableSet)
      (fun n m hnm q (hq : _ < _) => show _ < _ from (ENNReal.ofReal_le_ofReal (Nat.cast_le.2 hnm)).trans_lt hq) ⟨0, measure_ne_top _ _⟩
    suffices h6 : (((cha β 0 (Noi.all S₀ ω))[|A]).prod ((cha β k (Noi.all S₀ ω))[|B])) (⋂ n, Prod.mk (Noi.all S₀ ω) ⁻¹' far D F n) = 0 by
      rw [h6] at h3; exact h3
    rw [h1, h2]
    refine measure_mono_null (t := {p : Space d × Space d | ¬ (intDist (D (S₀.Hfine ω)).toExtMetric F p.1 p.2 < ∞) ∨ ¬ (p.1 ∈ A ∧ p.2 ∈ B)}) (fun p hp => ?_) ?_
    · by_contra hc
      simp only [mem_ofPred_eq, not_or, not_not] at hc
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc.1.ne
      have h4 : ENNReal.ofReal n < Lem.wd F (D (recX (Noi.all S₀ ω))) 0 p := mem_iInter.1 hp n
      rw [recX_all, show p = (p.1, p.2) from rfl, wd_eq_intDist hreg (hAF hc.2.1) (hBF hc.2.2), ENNReal.ofReal_natCast] at h4
      exact lt_asymm h4 hn
    · have h5 := hfin.and (ae_mem_prod (μ := chaosK S₀ β 0 ω) (ν := chaosK S₀ β k ω) hA hB)
      rw [ae_iff] at h5
      simpa only [not_and_or] using h5
  rw [lintegral_zero] at hlim
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hp)))
  exact ⟨n₀, fun n hn _ _ _ S => (key S n).trans_le (hn₀ n hn)⟩

end ChargeContinuity.B6
