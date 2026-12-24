import StrongConfluence.NoiPair
import StrongConfluence.StatementCheckPin

/-!
# The noise set-up: the joint law of the noise and of all fields does not depend on the setup

* `measurable_all`: `all S ω = (W, h, (H_r)_r, (X_r)_r)` is measurable, and (`map_all_eq`) it has the same law for any two setups with the same kernel. So a statement about these variables which holds for one setup holds for all; with
  `zoom` it holds in the coordinates `z + r·`.
* `isWholeSpaceField`, `isPinnedField`: `h` is a whole-space field, `h - (h,ρ)` is the field pinned by `ρ`, for every `ρ`.
* `field_ae`, `field_pairing`: `(h,ψ) = W(v_ψ)`, for tests of integral zero `v_ψ = testNoiseVector K ψ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Noi

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}

theorem field_ae (S : Setup K P) (φ : Test d) : (fun ω => field S ω φ) =ᵐ[P] S.W (prePinnedVector K φ) := S.isPrePinned.ae_pairing φ

theorem field_pairing (S : Setup K P) (ψ : ZeroMeanTest d) : (fun ω => field S ω ψ.1) =ᵐ[P] S.W (testNoiseVector K ψ) := by
  simpa only [prePinnedVector, ψ.2, zero_smul, sub_zero, smoothPinnedTest_of_integral_zero] using field_ae S ψ.1

theorem isWholeSpaceField (S : Setup K P) : AllChargeCovariance.IsWholeSpaceField (field S) P := Pin.field_iff.2 (S.isPrePinned.isWholeSpaceLGF S.whiteNoise)

/-- `h - (h,ρ)` is the field pinned by `ρ`. -/
theorem isPinnedField (S : Setup K P) (ρ : PinDensity (Space d)) : IsPinnedField ρ (pinned S ρ) P := Pin.isPinnedField_repin ρ (isWholeSpaceField S)

/-- the values of all variables: the noise, `h`, `H_r`, `X_r` -/
abbrev All (d : ℕ) : Type := (WhiteNoiseIndex d → ℝ) × Distribution d × (Scale → C(Space d, ℝ)) × (Scale → Distribution d)

def all (S : Setup K P) (ω : Ω) : All d := (fun v => S.W v ω, field S ω, fun r => H S r.1 ω, fun r => X S r.1 ω)

theorem measurable_all (S : Setup K P) : Measurable (all S) := by
  have h1 : Measurable fun ω v => S.W v ω := measurable_pi_iff.2 S.whiteNoise.measurable
  have h3 : Measurable fun ω (r : Scale) => H S r.1 ω := measurable_pi_iff.2 fun r => measurable_H S r.1
  have h4 : Measurable fun ω (r : Scale) => X S r.1 ω := measurable_pi_iff.2 fun r => measurable_X S r.1
  exact h1.prodMk ((measurable_field S).prodMk (h3.prodMk h4))

/-- indices of the evaluations -/
abbrev Idx (d : ℕ) : Type := WhiteNoiseIndex d ⊕ Test d ⊕ (Scale × Space d) ⊕ (Scale × Test d)

/-- all evaluations -/
def ev (p : All d) : Idx d → ℝ
  | .inl v => p.1 v
  | .inr (.inl φ) => p.2.1 φ
  | .inr (.inr (.inl q)) => p.2.2.1 q.1 q.2
  | .inr (.inr (.inr q)) => p.2.2.2 q.1 q.2

/-- the vectors of all evaluations -/
def vec (K : NoiseKernel d) : Idx d → WhiteNoiseIndex d
  | .inl v => v
  | .inr (.inl φ) => prePinnedVector K φ
  | .inr (.inr (.inl q)) => hvec K q.1.1 q.2
  | .inr (.inr (.inr q)) => fineVector K q.1 q.2

omit [NeZero d] in
theorem measurable_ev : Measurable (ev (d := d)) := by
  refine measurable_pi_iff.2 fun i => ?_
  rcases i with v | φ | q | q
  · exact (measurable_pi_apply v).comp measurable_fst
  · exact (measurable_distOn_apply φ).comp measurable_snd.fst
  · exact (ContinuousMap.measurable_iff_eval.1 ((measurable_pi_apply q.1).comp measurable_snd.snd.fst)) q.2
  · exact (measurable_distOn_apply q.2).comp ((measurable_pi_apply q.1).comp measurable_snd.snd.snd)

omit [NeZero d] in
/-- the evaluations generate the `σ`-algebra -/
theorem comap_ev : MeasurableSpace.comap (ev (d := d)) MeasurableSpace.pi = (inferInstance : MeasurableSpace (All d)) := by
  refine le_antisymm measurable_ev.comap_le ?_
  have h : ∀ i, Measurable[MeasurableSpace.comap (ev (d := d)) MeasurableSpace.pi] fun p : All d => ev p i := fun i =>
    (measurable_pi_apply (X := fun _ : Idx d => ℝ) i).comp (comap_measurable (ev (d := d)))
  have hid : Measurable[MeasurableSpace.comap (ev (d := d)) MeasurableSpace.pi] (id : All d → All d) := by
    let _ : MeasurableSpace (All d) := MeasurableSpace.comap (ev (d := d)) MeasurableSpace.pi
    have h1 : Measurable[MeasurableSpace.comap (ev (d := d)) MeasurableSpace.pi, MeasurableSpace.pi] fun p : All d => p.1 := measurable_pi_iff.2 fun v => h (.inl v)
    have h2 : Measurable[MeasurableSpace.comap (ev (d := d)) MeasurableSpace.pi, DistOn.measurableSpace _] fun p : All d => p.2.1 := measurable_distOn_iff.2 fun φ => h (.inr (.inl φ))
    have h3 : Measurable[MeasurableSpace.comap (ev (d := d)) MeasurableSpace.pi, MeasurableSpace.pi] fun p : All d => p.2.2.1 := measurable_pi_iff.2 fun r => ContinuousMap.measurable_iff_eval.2 fun x => h (.inr (.inr (.inl (r, x))))
    have h4 : Measurable[MeasurableSpace.comap (ev (d := d)) MeasurableSpace.pi, MeasurableSpace.pi] fun p : All d => p.2.2.2 := measurable_pi_iff.2 fun r => measurable_distOn_iff.2 fun φ => h (.inr (.inr (.inr (r, φ))))
    exact h1.prodMk (h2.prodMk (h3.prodMk h4))
  intro s hs
  exact hid hs

theorem ev_all_ae (S : Setup K P) (i : Idx d) : (fun ω => ev (all S ω) i) =ᵐ[P] S.W (vec K i) := by
  rcases i with v | φ | q | q
  · rfl
  · exact field_ae S φ
  · exact H_ae S q.1.2 q.2
  · exact X_ae S q.1 q.2

/-- **The joint law of the noise and of all fields is the same for all setups.** -/
theorem map_all_eq (S : Setup K P) (S' : Setup K P') : P.map (all S) = P'.map (all S') := by
  have hm : ∀ i, Measurable fun p : All d => ev p i := fun i => (measurable_pi_apply i).comp measurable_ev
  have h := S.whiteNoise.map_eq_of_ae_eq S'.whiteNoise (vec K) (X := fun i ω => ev (all S ω) i) (X' := fun i ω => ev (all S' ω) i)
    (fun i => (hm i).comp (measurable_all S)) (fun i => (hm i).comp (measurable_all S')) (ev_all_ae S) (ev_all_ae S')
  have h1 : (P.map (all S)).map ev = (P'.map (all S')).map ev := by
    rw [Measure.map_map measurable_ev (measurable_all S), Measure.map_map measurable_ev (measurable_all S')]; exact h
  refine Measure.ext fun s hs => ?_
  have hs : MeasurableSet[MeasurableSpace.comap (ev (d := d)) MeasurableSpace.pi] s := by rw [comap_ev]; exact hs
  obtain ⟨t, ht, rfl⟩ := hs
  have := congrArg (fun μ => μ t) h1
  simpa only [Measure.map_apply measurable_ev ht] using this

/-- Transfer of almost sure statements. -/
theorem ae_all_iff_all (S : Setup K P) (S' : Setup K P') {p : All d → Prop} (hp : MeasurableSet {x | p x}) : (∀ᵐ ω ∂P, p (all S ω)) ↔ ∀ᵐ ω ∂P', p (all S' ω) := by
  rw [← ae_map_iff (measurable_all S).aemeasurable hp, map_all_eq S S', ae_map_iff (measurable_all S').aemeasurable hp]

/-- Two setups with the same noise have the same fields, almost surely. -/
theorem all_ae_eq (S S' : Setup K P) (h : S.W = S'.W) : ∀ᵐ ω ∂P, field S ω = field S' ω ∧ (∀ x, S.g ω x = S'.g ω x) ∧ S.Hfine ω = S'.Hfine ω := by
  have h1 : IsCoarseVersion P S.W K fun x ω => S'.g ω x := h ▸ S'.coarse
  have h2 : IsFineVersion P S.W K ⟨1, zero_lt_one⟩ S'.Hfine := h ▸ S'.fine
  filter_upwards [S.coarse.ae_eq_forall h1, S01.fineVersion_ae_eq S.fine h2] with ω a b
  exact ⟨by rw [field, field, fineCoarseSum, fineCoarseSum, b, ContinuousMap.ext a], a, b⟩

end StrongConfluence.Noi
