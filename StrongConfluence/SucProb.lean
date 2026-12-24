import StrongConfluence.SucMeas
import StrongConfluence.LocUse
import StrongConfluence.PrpLaw
import StrongConfluence.CrsMain

/-!
# The successful shells, part (a), (b): the event that a shell is successful

* `nullMeasurable_shSucc`, `isLocal_shSucc` (a): `{Succ(z + r·A(a,b), C)}` is null-measurable, and almost surely equal to an event of the field on `U` modulo constants, for every open `U` which contains the closed shell.
* `prob_shSucc`, `tendsto_pS` (b): its probability `pS a b C` is the same for all fields, centres and scales, and tends to `1` as `C → ∞` (`0 < a < b ≤ a + 1`).

For (b) no quantile is needed: by the short cut (`PrpMain`) and the positivity of the crossing cost, almost surely the shell is successful for some constant, and success is monotone in the constant.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric hiding Test
open NonposCharge
open AllChargeCovariance hiding intDist
open StrongConfluence.Nrm StrongConfluence.Tkt
open scoped ENNReal

namespace StrongConfluence.Suc

variable {d : ℕ} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-! ### (a) -/

theorem nullMeasurable_shSucc (hd : 1 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (z : Space d) (r a b C : ℝ) (ρ' : PinDensity (Space d)) :
    NullMeasurableSet {g | ShSucc (nrm ξ ρ D g).toExtMetric z r a b C} (law ρ') := by
  have := isProb_law hd ρ'
  obtain ⟨R, hR, hRM⟩ := exists_succ_set (isOpen_shl z r a b) (isClosed_cshl z r a b) (isClosed_cshl z r a a) (isClosed_cshl z r b b) C
  have hf := aemeasurable_nrm_law hd hD ρ'
  have h1 : NullMeasurableSet (hf.mk _ ⁻¹' R) (law ρ') := (hR ((law ρ').map (hf.mk _))).preimage ⟨hf.measurable_mk, Measure.AbsolutelyContinuous.rfl⟩
  refine h1.congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hf.ae_eq_mk, (as_iff hd).1 ((as_good hD).repin inv_good ρ')] with g h2 h3
  rw [mem_preimage, ← h2]
  exact hRM _ h3.regular

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)}

/-- **The successful shells, part (a).** Success of a shell is an event of the field on every open neighbourhood of the closed shell. -/
theorem isLocal_shSucc (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (hh : IsWholeSpaceField h P) {U : Set (Space d)} (hU : IsOpen U) (z : Space d) (r a b C : ℝ) (hsub : cshl z r a b ⊆ U) :
    Mny.IsLocal P h U {ω | ShSucc (nrm ξ ρ D (h ω)).toExtMetric z r a b C} :=
  Loc.isLocal_shSucc hd hD hU z r a b C hsub (nullMeasurable_shSucc (by omega) hD z r a b C ρ) hh

theorem nullMeasurable_field (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (hh : IsWholeSpaceField h P) (z : Space d) (r a b C : ℝ) :
    NullMeasurableSet {ω | ShSucc (nrm ξ ρ D (h ω)).toExtMetric z r a b C} P :=
  (isLocal_shSucc hd hD hh isOpen_univ z r a b C (subset_univ _)).nullMeasurableSet (Pin.field_iff.1 hh).measurable

/-! ### Coordinates -/

/-- **Coordinates `z + r·`**, for all shells and constants at once: success for `D̃(h)` is success for the template `D̃(k_{z,r})`. -/
theorem shSucc_loc (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (hh : IsWholeSpaceField h P) (z : Space d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ (w : Space d) (s a b C : ℝ), ShSucc (nrm ξ ρ D (h ω)).toExtMetric (z + r • w) (r * s) a b C ↔ ShSucc (nrm ξ ρ D (loc (h ω) r z)).toExtMetric w s a b C := by
  filter_upwards [(as_scaling (by omega) hD z hr).field (inv_scalingAt hr z) P h hh] with ω hω w s a b C
  let r' : PosReal := ⟨r, hr⟩
  let σ : PosReal := ⟨_, unit_pos hr ξ q (h ω) z⟩
  have h1 : affMet 1 r' z (nrm ξ ρ D (h ω)).toExtMetric = smulMet σ (nrm ξ ρ D (loc (h ω) r z)).toExtMetric := ExtMetric.ext fun p => by
    obtain ⟨u, v⟩ := p
    rw [affMet_apply, smulMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul]
    exact hω u v
  rw [← shSucc_affMet_iff (D := (nrm ξ ρ D (h ω)).toExtMetric) (c := 1) (r := r') (z := z), h1]
  exact succ_smulMet_iff

/-! ### (b) -/

/-- `p(C)`: the probability that the shell `A(a,b)` is successful with the constant `C`, for the field pinned by `ρ₀` -/
def pS (ξ : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (a b C : ℝ) : ℝ≥0∞ := law (rho0 d) {g | ShSucc (nrm ξ ρ D g).toExtMetric 0 1 a b C}

theorem pS_mono (a b : ℝ) : Monotone (pS ξ ρ D a b) := fun _ _ hC => measure_mono fun _ h => Succ.mono h hC

/-- **The successful shells, part (b)**: the probability is the same for all whole-space fields, centres and scales. -/
theorem prob_shSucc (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (hh : IsWholeSpaceField h P) (z : Space d) {r : ℝ} (hr : 0 < r) (a b C : ℝ) :
    P {ω | ShSucc (nrm ξ ρ D (h ω)).toExtMetric z r a b C} = pS ξ ρ D a b C := by
  have hm : Measurable fun ω => loc (h ω) r z := (measurable_loc r z).comp (Pin.field_iff.1 hh).measurable
  have hl := map_loc (by omega : 1 ≤ d) hh hr z
  have h1 : {ω | ShSucc (nrm ξ ρ D (h ω)).toExtMetric z r a b C} =ᵐ[P] (fun ω => loc (h ω) r z) ⁻¹' {g | ShSucc (nrm ξ ρ D g).toExtMetric 0 1 a b C} := by
    refine eventuallyEqSet_iff.2 ((shSucc_loc hd hD hh z hr).mono fun ω h => ?_)
    have h2 := h 0 1 a b C
    rwa [smul_zero, add_zero, mul_one] at h2
  rw [measure_congr h1, pS, ← hl, Measure.map_apply₀ hm.aemeasurable]
  rw [hl]; exact nullMeasurable_shSucc (by omega) hD 0 1 a b C _

end

/-- almost surely the shell is successful for some constant -/
theorem ae_exists_succ (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ a + 1) :
    ∀ᵐ g ∂law (rho0 d), ∃ n : ℕ, ShSucc (nrm ξ ρ D g).toExtMetric 0 1 a b n := by
  have hd1 : 1 ≤ d := by omega
  have := isProb_law hd1 (rho0 d)
  have hh := (pinned_law hd1 (rho0 d)).field
  obtain ⟨C, -, H⟩ := Prp.short_law hd hξ hD b one_pos
  obtain ⟨Z, -, -, -, hZ⟩ := H a (b - a) ha (sub_pos.2 hab) (by linarith) (by linarith)
  filter_upwards [hZ (law (rho0 d)) id hh 0 1 one_pos, Crs.cross_pos hD (law (rho0 d)) id hh] with g h1 h2
  rw [add_sub_cancel] at h1
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (h2 0 1 a b one_pos hab).1.ne' (ENNReal.ofReal_ne_top (r := Nrm.unit ξ q (id g) 1 0 * Z (loc (id g) 1 0)))
  refine ⟨n + 2, ?_⟩
  have h3 := (h1.mono (y' := ENNReal.ofReal n * shCross (nrm ξ ρ D g).toExtMetric 0 1 a b) (by rw [ENNReal.ofReal_natCast]; exact hn.le)).succ zero_le_one (Nat.cast_nonneg n)
  exact h3.mono (by push_cast; linarith)

/-- **The successful shells, part (b)**: `p(C) → 1`. -/
theorem tendsto_pS (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ a + 1) : Tendsto (pS ξ ρ D a b) atTop (𝓝 1) := by
  have := isProb_law (by omega : 1 ≤ d) (rho0 d)
  have h1 : Tendsto (fun n : ℕ => pS ξ ρ D a b n) atTop (𝓝 1) := by
    have h2 := tendsto_measure_iUnion_atTop (μ := law (rho0 d)) (s := fun n : ℕ => {g | ShSucc (nrm ξ ρ D g).toExtMetric 0 1 a b n}) fun m n hmn g hg => Succ.mono hg (Nat.cast_le.2 hmn)
    have h3 : law (rho0 d) (⋃ n : ℕ, {g | ShSucc (nrm ξ ρ D g).toExtMetric 0 1 a b n}) = 1 := by
      rw [← measure_univ (μ := law (rho0 d))]
      exact measure_congr (eventuallyEqSet_iff.2 ((ae_exists_succ hd hξ hD ha hab hb).mono fun g hg => iff_of_true (mem_iUnion.2 hg) (mem_univ _)))
    rwa [h3] at h2
  refine tendsto_order.2 ⟨fun p hp => ?_, fun p hp => Eventually.of_forall fun C => (prob_le_one (μ := law (rho0 d))).trans_lt hp⟩
  obtain ⟨n, hn⟩ := (h1.eventually (lt_mem_nhds hp)).exists
  exact (eventually_ge_atTop (n : ℝ)).mono fun C hC => hn.trans_le (pS_mono a b hC)

/-- every probability below `1` is reached -/
theorem exists_const (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ a + 1) {p : ℝ} (hp : p < 1) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K, K₀ ≤ K → ENNReal.ofReal p ≤ pS ξ ρ D a b K := by
  have h1 : ENNReal.ofReal p < 1 := by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hp
  obtain ⟨K₀, h2, h3⟩ := (((tendsto_pS hd hξ hD ha hab hb).eventually (lt_mem_nhds h1)).and (eventually_gt_atTop 0)).exists
  exact ⟨K₀, h3, fun K hK => h2.le.trans (pS_mono a b hK)⟩

end StrongConfluence.Suc
