import LBMHigherDim.Brownian.StrongMarkov

/-!
# Invariances of the Wiener law: signed coordinate permutations (blueprint L2, Lemma 5.13, "Concatenation")

The `d`-dimensional Wiener law `W = euclideanWienerLaw d` (BouRabeeGwynne) is invariant under every signed coordinate
permutation `v ↦ (ε_i v_{σ i})_i` (`ε_i = ±1`) applied pathwise: in particular under coordinate permutations, under the
reflections `v ↦ v − 2 v_i e_i` in the coordinate hyperplanes, and under `v ↦ −v`. Consequently
`(P_x).map (U ∘ ·) = P_{U x}`.

Route: the image law is again a standard Brownian law (BouRabeeGwynne's `IsStandardBrownianLaw`: coordinates are Brownian,
by Mathlib's `IsBrownianReal.neg`, and independent, by reindexing and `iIndepFun.comp`), so it equals `W` by
BouRabeeGwynne's `standardBrownianLaw_unique`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne

variable {d : ℕ}

/-! ### General transfer lemmas -/

/-- A real process on `Ω'` is Brownian under `P.map Φ` if its pull-back along `Φ` is Brownian under `P` (continuous paths). -/
theorem isBrownianReal_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {Φ : Ω → Ω'} (hΦ : Measurable Φ) {X : ℝ≥0 → Ω' → ℝ} (hX : Measurable fun ω' t => X t ω')
    (hcont : ∀ ω', Continuous fun t => X t ω') (h : IsBrownianReal (fun t ω => X t (Φ ω)) P) :
    IsBrownianReal X (P.map Φ) where
  toIsPreBrownianReal := by
    constructor
    intro I
    have hm : Measurable fun ω' => I.restrict fun s => X s ω' := I.measurable_restrict.comp hX
    refine ⟨hm.aemeasurable, ?_⟩
    rw [Measure.map_map hm hΦ]
    exact (h.hasLaw I).map_eq
  cont := Filter.Eventually.of_forall hcont

/-- Independence transfers to a push-forward. -/
theorem iIndepFun_map_of {Ω Ω' ι : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {Φ : Ω → Ω'} (hΦ : Measurable Φ) {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {X : ∀ i, Ω' → β i} (hX : ∀ i, Measurable (X i)) (h : iIndepFun (fun i ω => X i (Φ ω)) P) :
    iIndepFun X (P.map Φ) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)]
  rw [iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => X i (Φ ω))
    (fun i => ((hX i).comp hΦ).aemeasurable)] at h
  rw [Measure.map_map (Measurable.of_eval hX) hΦ]
  simp_rw [Measure.map_map (hX _) hΦ]
  exact h

/-- Independence is preserved by reindexing along a permutation. -/
theorem iIndepFun_perm {Ω ι β : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace β] {X : ι → Ω → β} (hX : ∀ i, Measurable (X i)) (h : iIndepFun X P) (σ : Equiv.Perm ι) :
    iIndepFun (fun i => X (σ i)) P := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX _).aemeasurable)] at h ⊢
  have hmp := (measurePreserving_piCongrLeft (fun i => P.map (X i)) σ).symm
  have hfun : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι => β) σ).symm = fun g i => g (σ i) := by
    funext g i; rfl
  have h1 : P.map (fun ω i => X (σ i) ω) = (P.map fun ω j => X j ω).map (fun g i => g (σ i)) := by
    rw [Measure.map_map (Measurable.of_eval fun i => measurable_pi_apply (σ i))
      (Measurable.of_eval hX)]
    rfl
  rw [h1, h, ← hfun, hmp.map_eq]

/-! ### Pathwise linear maps and signed coordinate permutations -/

/-- Pathwise application of a continuous linear map `U` of `ℝ^d`: `(U ω)_t = U(ω_t)`. -/
def mapPath (U : Euc d →L[ℝ] Euc d) (ω : BrownianPath d) : BrownianPath d :=
  ⟨fun t => U (ω t), U.continuous.comp ω.continuous⟩

@[simp] theorem mapPath_apply (U : Euc d →L[ℝ] Euc d) (ω : BrownianPath d) (t : ℝ≥0) :
    mapPath U ω t = U (ω t) := rfl

theorem measurable_mapPath (U : Euc d →L[ℝ] Euc d) : Measurable (mapPath U) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => U.continuous.measurable.comp (continuous_eval_const t).measurable

/-- `U` preserves the `d`-dimensional Wiener law (applied pathwise). -/
def IsWienerInvariant (U : Euc d →L[ℝ] Euc d) : Prop :=
  (euclideanWienerLaw d).map (mapPath U) = euclideanWienerLaw d

/-- The signed coordinate permutation `v ↦ (ε_i v_{σ i})_i` of `ℝ^d`. -/
noncomputable def signPerm (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℝ) : Euc d →L[ℝ] Euc d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => ε i * v (σ i)
      map_add' := fun v w => by ext i; simp [mul_add]
      map_smul' := fun c v => by ext i; simp; ring }

@[simp] theorem signPerm_apply (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℝ) (v : Euc d) (i : Fin d) :
    signPerm σ ε v i = ε i * v (σ i) := rfl

/-- The image of the Wiener law under a signed coordinate permutation (`ε_i = ±1`) is a standard Brownian law. -/
theorem isStandardBrownianLaw_map_signPerm (σ : Equiv.Perm (Fin d)) {ε : Fin d → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsStandardBrownianLaw ((euclideanWienerLaw d).map (mapPath (signPerm σ ε))) := by
  have hΦ := measurable_mapPath (signPerm σ ε)
  refine ⟨inferInstance, fun i => ?_, ?_⟩
  · refine isBrownianReal_map hΦ (measurable_brownianCoordinatePath i) (fun ω => by fun_prop) ?_
    have hB := isBrownianReal_euclideanWienerLaw (d := d) (σ i)
    rcases hε i with h | h
    · convert hB using 3 with t ω
      simp [h]
    · convert hB.neg using 3 with t ω
      simp [h]
  · refine iIndepFun_map_of hΦ (fun i => measurable_brownianCoordinatePath i) ?_
    have h1 := iIndepFun_perm (fun i => measurable_brownianCoordinatePath i)
      (iIndepFun_coordinates_euclideanWienerLaw d) σ
    exact h1.comp (fun i (b : ℝ≥0 → ℝ) t => ε i * b t) (fun i => by fun_prop)

/-- **Invariance of the Wiener law under signed coordinate permutations** (`ε_i = ±1`): coordinate permutations,
reflections in coordinate hyperplanes, and `v ↦ −v`. -/
theorem isWienerInvariant_signPerm (σ : Equiv.Perm (Fin d)) {ε : Fin d → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsWienerInvariant (signPerm σ ε) :=
  standardBrownianLaw_unique (isStandardBrownianLaw_map_signPerm σ hε) (isStandardBrownianLaw_euclideanWienerLaw d)

/-- Invariance under coordinate permutations. -/
theorem isWienerInvariant_perm (σ : Equiv.Perm (Fin d)) : IsWienerInvariant (signPerm σ fun _ => 1) :=
  isWienerInvariant_signPerm σ fun _ => Or.inl rfl

/-- The reflection `v ↦ v − 2 v_i e_i` in the coordinate hyperplane `{v_i = 0}`. -/
noncomputable def reflectCoord (i : Fin d) : Euc d →L[ℝ] Euc d :=
  signPerm 1 fun j => if j = i then -1 else 1

theorem reflectCoord_apply (i : Fin d) (v : Euc d) (j : Fin d) :
    reflectCoord i v j = if j = i then -v j else v j := by
  simp only [reflectCoord, signPerm_apply, Equiv.Perm.coe_one, id_eq]
  split_ifs <;> ring

/-- Invariance under the reflection in a coordinate hyperplane. -/
theorem isWienerInvariant_reflectCoord (i : Fin d) : IsWienerInvariant (reflectCoord i) :=
  isWienerInvariant_signPerm 1 fun j => by by_cases h : j = i <;> simp [h]

/-- Invariance under `v ↦ −v`. -/
theorem isWienerInvariant_neg : IsWienerInvariant (-ContinuousLinearMap.id ℝ (Euc d)) := by
  have h : (-ContinuousLinearMap.id ℝ (Euc d)) = signPerm 1 fun _ => -1 := by
    ext v i; simp
  rw [h]
  exact isWienerInvariant_signPerm 1 fun _ => Or.inr rfl

/-- The start-`x` law: `(P_x).map (U ∘ ·) = P_{U x}` for a Wiener-invariant `U`. -/
theorem bm_map_mapPath {U : Euc d →L[ℝ] Euc d} (hU : IsWienerInvariant U) (x : Euc d) :
    (bm x).map (mapPath U) = bm (U x) := by
  have hsx : Measurable fun ω : BrownianPath d => ContinuousMap.const ℝ≥0 x + ω := measurable_startShift x
  have hsUx : Measurable fun ω : BrownianPath d => ContinuousMap.const ℝ≥0 (U x) + ω := measurable_startShift (U x)
  have hcomm : (mapPath U ∘ fun ω : BrownianPath d => ContinuousMap.const ℝ≥0 x + ω) =
      (fun ω : BrownianPath d => ContinuousMap.const ℝ≥0 (U x) + ω) ∘ mapPath U := by
    funext ω; ext t : 1; simp
  rw [bm, bm, Measure.map_map (measurable_mapPath U) hsx, hcomm,
    ← Measure.map_map hsUx (measurable_mapPath U), hU]

end LBMHigherDim
