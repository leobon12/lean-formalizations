import AlmostSureLFPP.CubCt
import AlmostSureLFPP.SlfLevel

/-!
# Step CUb, part 5: contact at a level

`prob_contact`: the package at the depth `v - j` bounds the probability that the cutoff metric at the depth `v` has no contact at `(z, 2^{-j})`. It uses the exact scaling (`Slf.exists_level`), the law of the cutoff (`Slf.main_law`), and that the set of fields with contact is a Borel set. No depth threshold is lost.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Cub
variable {d : ℕ} {ψ : ℝ}

theorem contact_nfld (hψ : 0 < ψ) (a : ℝ) (φ : C(Space d, ℝ)) {z : Space d} {r C : ℝ} (hr : 0 < r) : Contact (pathMet ψ (nfld ψ a φ)) z r C ↔ Contact (pathMet ψ φ) z r C := by
  constructor
  · intro h; have := contact_change hψ (φ' := φ) (c := Real.log a / ψ) (η := 0) hr (fun x _ => by simp [nfld]) h; simpa using this
  · intro h; have := contact_change hψ (φ' := nfld ψ a φ) (c := -(Real.log a / ψ)) (η := 0) hr (fun x _ => by simp [nfld]) h; simpa using this

theorem measurableSet_contact (hψ : 0 < ψ) (z : Space d) {r : ℝ} (hr : 0 < r) (C : ℝ) : MeasurableSet {f : C(Space d, ℝ) | Contact (pathMet ψ f) z r C} :=
  meas_contact (φ := fun f : C(Space d, ℝ) => f) hψ C hr 0 fun x _ => (ContinuousMap.measurable_iff_eval.1 measurable_id x).sub (ContinuousMap.measurable_iff_eval.1 measurable_id 0)

theorem lvl_contact {ψ q : ℝ} {a : Scale → ℝ} {v : ℝ} {D T : ExtMetric (Space d)} {z : Space d} {j : ℕ} {c C : ℝ} : Contact (lvl ψ q a v D T z j c).2 0 1 C ↔ Contact T z (rad j) C := by
  have e : affE (rad j) z (0 : Space d) = z := by rw [affE_apply]; simp
  rw [lvl, contact_aff, e, mul_one]

theorem adm_of_ker [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W W' : World (d := d) P} (hk : W.ker = W'.ker) {o : Option (Mollifier d)} {ρ₀ : ℝ} (h : W.Adm o ρ₀) : W'.Adm o ρ₀ := by
  cases W <;> cases W' <;> cases o <;> first | exact h | exact absurd hk (by simp [World.ker])

theorem prob_contact [NeZero d] (hd : 2 ≤ d) {ψ q : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P)
    {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) {v : ℝ} {j : ℕ} (hj : (j : ℝ) ≤ v) {Λ p : ℝ} (hp : W.Pkg o ψ a D Λ p (v - j)) (z : Space d) :
    P {ω | ¬ Contact (pathMet ψ (W.cut o (dep v) ω)) z (rad j) Λ} ≤ ENNReal.ofReal p := by
  have hr : (0 : ℝ) < rad j := (rad j).2
  obtain ⟨W', hk, H⟩ := Slf.exists_level hd P W z j
  have hae := H ψ q D hD o ρ₀ ho a ha v (Or.inr hj)
  have hε : W.ker = none ∨ (dep (v - j)).1 ≤ 1 := Or.inr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))
  obtain ⟨hm, hlaw⟩ := Slf.main_law d hd P P W W' hk.symm o ρ₀ ho (dep (v - j)) hε
  have hO : MeasurableSet {f : C(Space d, ℝ) | ¬ Contact (pathMet ψ f) 0 1 Λ} := (measurableSet_contact hψ 0 one_pos Λ).compl
  have hS : MeasurableSet {p : Distribution d × C(Space d, ℝ) | ¬ Contact (pathMet ψ p.2) 0 1 Λ} := measurable_snd hO
  have h1 : P {ω | ¬ Contact (pathMet ψ (W.cut o (dep v) ω)) z (rad j) Λ} ≤ P {ω | ¬ Contact (pathMet ψ (W'.cut o (dep (v - j)) ω)) 0 1 Λ} := by
    refine measure_mono_ae ?_
    filter_upwards [hae] with ω hω hc hc'
    refine hc ?_
    have h2 := (contact_nfld hψ (a (dep (v - j))) (W'.cut o (dep (v - j)) ω) one_pos).2 hc'
    have h3 : (lvl ψ q a v (W.M D ω) (W.T o ψ a v ω) z j (HigherDimLQGMetric.sphereAvg (W.h ω) (rad j) z)).2 = W'.T o ψ a (v - j) ω := by rw [hω]
    change Contact (W'.T o ψ a (v - j) ω) 0 1 Λ at h2
    rw [← h3, lvl_contact] at h2
    exact (contact_nfld hψ _ _ hr).1 h2
  refine h1.trans ?_
  have hm' : AEMeasurable (fun ω => (W'.h ω, W'.cut o (dep (v - j)) ω)) P := (Slf.main_law d hd P P W' W hk o ρ₀ (adm_of_ker hk.symm ho) (dep (v - j)) (hk ▸ hε)).1
  have h4 := congrArg (fun μ : Measure (Distribution d × C(Space d, ℝ)) => μ {p | ¬ Contact (pathMet ψ p.2) 0 1 Λ}) hlaw
  simp only [Measure.map_apply_of_aemeasurable hm hS, Measure.map_apply_of_aemeasurable hm' hS] at h4
  have h6 : P ((fun ω => (W.h ω, W.cut o (dep (v - j)) ω)) ⁻¹' {p | ¬ Contact (pathMet ψ p.2) 0 1 Λ}) ≤ P {ω | ¬ PkgEv (W.M D ω) (W.T o ψ a (v - j) ω) Λ (gap (v - j))} :=
    measure_mono fun ω hω h => hω ((contact_nfld hψ _ _ one_pos).1 h.half_T.contact)
  exact h4.symm.le.trans (h6.trans hp)

end AlmostSureLFPP.Cub
