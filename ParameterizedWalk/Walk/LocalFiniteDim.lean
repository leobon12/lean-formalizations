import ParameterizedWalk.Walk.LocalLaw

/-!
# The finite-dimensional distributions of the stopped walk are local (Paper Lemma 2.22) (PW-WP3C)

* `tendsto_margin`: the one-time marginals of the stopped walk are right continuous;
* `LocalWalks.margin_local`: they are local (Laplace inversion);
* `law_stoppedEvent_of_mem`, `law_stoppedEvent_of_notMem`: the recursion for the finite-dimensional distributions: the Markov
  property at the first time if the walk is still alive, and freezing if it has stopped;
* `LocalWalks.law_stoppedEvent_local`: the finite-dimensional distributions are local;
* `LocalWalks.map_stoppedLocal_eq`: **Paper Lemma 2.22, first assertion, as an equality of laws on the cylinder σ-algebra** for the
  stopped trajectories, relabelled by the common vertices (`stoppedLocal`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

universe u

namespace ParameterizedWalk

open ReflectedWalk Theorem16

/-! ## One walk -/

section One

variable {V : Type u} [Countable V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}
  {S : Set V}

/-- **The marginals of the stopped walk are right continuous.** -/
theorem tendsto_margin (h : IsReflectedWalk G w hmin 𝓧) (z v : V) (t : ℝ≥0) :
    Tendsto (margin 𝓧 S z v) (𝓝[>] t) (𝓝 (margin 𝓧 S z v t)) := by
  classical
  have hmeas : ∀ s : ℝ≥0, MeasurableSet {ω | walkStoppedAt S s (𝓧.trajectory ω) = some v} := fun s =>
    (measurable_stoppedAt S s).comp (measurable_trajectory 𝓧) (Theorem16.measurableSet_option {some v})
  have hrep : ∀ s, margin 𝓧 S z v s =
      ∫⁻ ω, {ω | walkStoppedAt S s (𝓧.trajectory ω) = some v}.indicator 1 ω ∂𝓧.P z := fun s => by
    rw [lintegral_indicator_one (hmeas s)]
    rfl
  rw [show margin 𝓧 S z v = fun s => ∫⁻ ω, {ω | walkStoppedAt S s (𝓧.trajectory ω) = some v}.indicator 1 ω ∂𝓧.P z from
    funext hrep]
  show Tendsto _ _ (𝓝 (∫⁻ ω, {ω | walkStoppedAt S t (𝓧.trajectory ω) = some v}.indicator 1 ω ∂𝓧.P z))
  refine tendsto_lintegral_filter_of_dominated_convergence (μ := 𝓧.P z) (l := 𝓝[>] t) (fun _ => 1)
    (Eventually.of_forall fun s => measurable_one.indicator (hmeas s))
    (Eventually.of_forall fun s => ae_of_all _ fun ω => indicator_le_self' (fun _ _ => zero_le) ω) (by simp) ?_
  obtain ⟨-, hdef, -⟩ := h z
  filter_upwards [ae_rightRegular h z, hdef t] with ω hreg hω
  obtain ⟨ε, hε, hc⟩ := exists_stoppedAt_right_const (S := S) hreg hω.1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hε)] with s hs
  have : walkStoppedAt S s (𝓧.trajectory ω) = walkStoppedAt S t (𝓧.trajectory ω) := hc s ⟨hs.1.le, hs.2⟩
  have hiff : ω ∈ {ω | walkStoppedAt S t (𝓧.trajectory ω) = some v} ↔ ω ∈ {ω | walkStoppedAt S s (𝓧.trajectory ω) = some v} := by
    simp only [mem_ofPred_eq, this]
  by_cases hm : ω ∈ {ω | walkStoppedAt S t (𝓧.trajectory ω) = some v}
  · rw [indicator_of_mem hm, indicator_of_mem (hiff.1 hm)]
  · rw [indicator_of_notMem hm, indicator_of_notMem (fun hc => hm (hiff.2 hc))]

/-- The event that the stopped walk takes prescribed values at finitely many times. -/
def stoppedEvent {L : Type*} (S : Set V) (e : L → V) (I : Finset ℝ≥0) (g : ℝ≥0 → L) : Set (Trajectory V) :=
  {γ | ∀ t ∈ I, walkStoppedAt S t γ = some (e (g t))}

lemma measurableSet_stoppedEvent {L : Type*} (S : Set V) (e : L → V) (I : Finset ℝ≥0) (g : ℝ≥0 → L) :
    MeasurableSet (stoppedEvent S e I g) := by
  have h : stoppedEvent S e I g = ⋂ t ∈ I, (walkStoppedAt S t) ⁻¹' {some (e (g t))} := by
    ext γ
    simp [stoppedEvent]
  rw [h]
  exact MeasurableSet.biInter I.countable_toSet fun t _ =>
    measurable_stoppedAt S t (Theorem16.measurableSet_option _)

lemma law_apply_stoppedEvent {L : Type*} (e : L → V) (I : Finset ℝ≥0) (g : ℝ≥0 → L) (z : V) :
    𝓧.law z (stoppedEvent S e I g) = 𝓧.P z (𝓧.trajectory ⁻¹' stoppedEvent S e I g) :=
  Measure.map_apply (measurable_trajectory 𝓧) (measurableSet_stoppedEvent S e I g)

/-- **The recursion when the walk is still alive at the first time `t₀`: the Markov property.** -/
theorem law_stoppedEvent_of_mem {L : Type*} (h : IsReflectedWalk G w hmin 𝓧) {e : L → V} (I : Finset ℝ≥0) (g : ℝ≥0 → L)
    {t₀ : ℝ≥0} (ht₀ : t₀ ∈ I) (hmin₀ : ∀ t ∈ I, t₀ ≤ t) (hy : e (g t₀) ∈ S) (z : V) :
    𝓧.law z (stoppedEvent S e I g) = margin 𝓧 S z (e (g t₀)) t₀ *
      𝓧.law (e (g t₀)) (stoppedEvent S e ((I.erase t₀).image fun t => t - t₀) (fun s => g (s + t₀))) := by
  classical
  set y := e (g t₀) with hyd
  set B := stoppedEvent S e ((I.erase t₀).image fun t => t - t₀) (fun s => g (s + t₀)) with hB
  have hBm : MeasurableSet B := measurableSet_stoppedEvent S e _ _
  -- the past event
  let A₀ : Set (Set.Iic t₀ → Option V) :=
    {f | ∀ (k j : ℕ) (hq : dyadicTime k j < t₀), f ⟨dyadicTime k j, mem_Iic.2 hq.le⟩ ∉ some '' Sᶜ}
  have hA₀ : MeasurableSet A₀ := by
    have : A₀ = ⋂ (k : ℕ) (j : ℕ) (hq : dyadicTime k j < t₀),
        ((fun f : Set.Iic t₀ → Option V => f ⟨dyadicTime k j, mem_Iic.2 hq.le⟩) ⁻¹' (some '' Sᶜ))ᶜ := by
      ext f
      simp [A₀]
    rw [this]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun j => MeasurableSet.iInter fun hq => ?_
    exact (measurable_pi_apply (⟨dyadicTime k j, mem_Iic.2 hq.le⟩ : Set.Iic t₀)
      (Theorem16.measurableSet_option (some '' Sᶜ))).compl
  have hmar : {ω | walkStoppedAt S t₀ (𝓧.trajectory ω) = some y} = pastPath 𝓧.X t₀ ⁻¹' A₀ ∩ {ω | 𝓧.X t₀ ω = some y} := by
    ext ω
    simp only [mem_ofPred_eq, stoppedAt_eq_some_iff, hy, true_and, not_true_eq_false, false_and, or_false,
      mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun k j hq hmem => h1 (Or.inr ⟨k, j, hq, hmem⟩), h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rintro (h3 | ⟨k, j, hq, h3⟩)
      · obtain ⟨p, hp, hpv⟩ := h3
        have h2' : 𝓧.trajectory ω t₀ = some y := h2
        rw [h2'] at hpv
        exact hp (Option.some.inj hpv ▸ hy)
      · exact h1 k j hq h3
  have hpath : 𝓧.trajectory ⁻¹' stoppedEvent S e I g =ᵐ[𝓧.P z]
      {ω | walkStoppedAt S t₀ (𝓧.trajectory ω) = some y} ∩ shiftedPath 𝓧.X t₀ ⁻¹' B := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_rightRegular h z] with ω hreg
    have hshift : shiftedPath 𝓧.X t₀ ω = shiftTraj t₀ (𝓧.trajectory ω) := rfl
    constructor
    · intro hω
      have h0 : walkStoppedAt S t₀ (𝓧.trajectory ω) = some y := hω t₀ ht₀
      have halive := ((stoppedAt_eq_some_of_mem hreg hy).1 h0).1
      refine ⟨h0, ?_⟩
      rw [mem_preimage, hshift]
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      have ht' := Finset.mem_of_mem_erase ht
      show walkStoppedAt S (t - t₀) (shiftTraj t₀ (𝓧.trajectory ω)) = some (e (g (t - t₀ + t₀)))
      rw [← stoppedAt_shift hreg halive, tsub_add_cancel_of_le (hmin₀ t ht')]
      exact hω t ht'
    · rintro ⟨h0, hfut⟩
      have h0' : walkStoppedAt S t₀ (𝓧.trajectory ω) = some y := h0
      have halive := ((stoppedAt_eq_some_of_mem hreg hy).1 h0').1
      intro t ht
      by_cases htt : t = t₀
      · subst htt
        exact h0'
      · have hs : t - t₀ ∈ (I.erase t₀).image fun t => t - t₀ :=
          Finset.mem_image.2 ⟨t, Finset.mem_erase.2 ⟨htt, ht⟩, rfl⟩
        have hval : walkStoppedAt S (t - t₀) (shiftTraj t₀ (𝓧.trajectory ω)) = some (e (g (t - t₀ + t₀))) :=
          hfut (t - t₀) hs
        rw [← stoppedAt_shift hreg halive, tsub_add_cancel_of_le (hmin₀ t ht)] at hval
        exact hval
  obtain ⟨-, -, -, -, -, hM, -⟩ := h z
  rw [law_apply_stoppedEvent, measure_congr hpath, hmar, margin, hmar]
  exact markov_rectangle 𝓧.measurable_X hM t₀ y hA₀ hBm

/-- **The recursion when the walk has stopped at the first time: freezing.** -/
theorem law_stoppedEvent_of_notMem {L : Type*} (h : IsReflectedWalk G w hmin 𝓧) {e : L → V} (hinj : Function.Injective e)
    (I : Finset ℝ≥0) (g : ℝ≥0 → L) {t₀ : ℝ≥0} (ht₀ : t₀ ∈ I) (hmin₀ : ∀ t ∈ I, t₀ ≤ t) (hy : e (g t₀) ∉ S) (z : V) :
    open Classical in 𝓧.law z (stoppedEvent S e I g) =
      if ∀ t ∈ I, g t = g t₀ then margin 𝓧 S z (e (g t₀)) t₀ else 0 := by
  classical
  have hfrozen : ∀ {γ : Trajectory V}, RightRegular γ → walkStoppedAt S t₀ γ = some (e (g t₀)) → ∀ t ∈ I,
      walkStoppedAt S t γ = some (e (g t₀)) := by
    intro γ hreg h0 t ht
    obtain ⟨t', ht', h1, h2⟩ := (stoppedAt_eq_some_of_notMem hreg hy).1 h0
    exact (stoppedAt_eq_some_of_notMem hreg hy).2 ⟨t', ht'.trans (hmin₀ t ht), h1, h2⟩
  rw [law_apply_stoppedEvent]
  by_cases hall : ∀ t ∈ I, g t = g t₀
  · rw [ite_eq_left_iff.2 fun hc => absurd hall hc, margin]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [ae_rightRegular h z] with ω hreg
    constructor
    · intro hω
      exact hω t₀ ht₀
    · intro h0 t ht
      rw [hall t ht]
      exact hfrozen hreg h0 t ht
  · rw [ite_eq_right_iff.2 fun hc => absurd hc hall]
    push Not at hall
    obtain ⟨t, ht, hne⟩ := hall
    refine measure_mono_null ?_ (ae_iff.1 (ae_rightRegular h z))
    intro ω hω
    simp only [mem_ofPred_eq]
    intro hreg
    have h1 := hω t ht
    have h2 := hfrozen hreg (hω t₀ ht₀) t ht
    rw [h1] at h2
    exact hne (hinj (Option.some.inj h2))

end One

/-! ## Two walks -/

section Local

variable {L V V' : Type u} [Countable V] [Nontrivial V] [Countable V'] [Nontrivial V']
  {G : ConductanceGraph V} {G' : ConductanceGraph V'} {w : V → ℝ} {w' : V' → ℝ}
  {hmin : G.EnergyMinimizer} {hmin' : G'.EnergyMinimizer} {𝓧 : ProcessFamily V} {𝓧' : ProcessFamily V'}
  {e : L → V} {e' : L → V'} {W : Set L}
  (D : LocalWalks G G' w w' hmin hmin' 𝓧 𝓧' e e' W)

include D

/-- **The one-time marginals of the stopped walk are local.** -/
theorem LocalWalks.margin_local (z l : L) :
    margin 𝓧 (e '' W) (e z) (e l) = margin 𝓧' (e' '' W) (e' z) (e' l) := by
  refine eq_of_forall_laplaceInt_eq (measurable_margin D.walk _ _) (measurable_margin D.walk' _ _)
    (margin_le_one _ _ _ _) (margin_le_one _ _ _ _) (fun lam hlam => ?_)
    (tendsto_margin D.walk _ _) (tendsto_margin D.walk' _ _)
  rw [← lintegral_stoppedOccupation D.walk, ← lintegral_stoppedOccupation D.walk']
  exact D.lintegral_occupation_local hlam z l

/-- **The finite-dimensional distributions of the stopped walk are local.** -/
theorem LocalWalks.law_stoppedEvent_local (I : Finset ℝ≥0) (g : ℝ≥0 → L) (z : L) :
    𝓧.law (e z) (stoppedEvent (e '' W) e I g) = 𝓧'.law (e' z) (stoppedEvent (e' '' W) e' I g) := by
  classical
  induction hc : I.card using Nat.strong_induction_on generalizing I g z with
  | _ n ih =>
    by_cases hI : I.Nonempty
    · set t₀ := I.min' hI with ht₀def
      have ht₀ : t₀ ∈ I := I.min'_mem hI
      have hmin₀ : ∀ t ∈ I, t₀ ≤ t := fun t ht => I.min'_le t ht
      by_cases hl : g t₀ ∈ W
      · have hy : e (g t₀) ∈ e '' W := mem_image_of_mem e hl
        have hy' : e' (g t₀) ∈ e' '' W := mem_image_of_mem e' hl
        rw [law_stoppedEvent_of_mem D.walk I g ht₀ hmin₀ hy, law_stoppedEvent_of_mem D.walk' I g ht₀ hmin₀ hy',
          D.margin_local z (g t₀)]
        congr 1
        refine ih _ ?_ _ _ _ rfl
        rw [← hc]
        calc _ ≤ (I.erase t₀).card := Finset.card_image_le
          _ < I.card := Finset.card_erase_lt_of_mem ht₀
      · have hy : e (g t₀) ∉ e '' W := fun hc => hl (D.iso.inj.mem_set_image.1 hc)
        have hy' : e' (g t₀) ∉ e' '' W := fun hc => hl (D.iso.inj'.mem_set_image.1 hc)
        rw [law_stoppedEvent_of_notMem D.walk D.iso.inj I g ht₀ hmin₀ hy,
          law_stoppedEvent_of_notMem D.walk' D.iso.inj' I g ht₀ hmin₀ hy', D.margin_local z (g t₀)]
    · have hI' : I = ∅ := Finset.not_nonempty_iff_eq_empty.1 hI
      subst hI'
      simp [stoppedEvent]

omit D in
open Classical in
/-- The local vertex of a vertex (`∞` if it is not local). -/
noncomputable def relabel {L V : Type*} (e : L → V) (o : Option V) : Option L :=
  o.bind fun v => if h : ∃ l, e l = v then some h.choose else none

omit D in
lemma relabel_eq_some_iff {L V : Type*} {e : L → V} (hinj : Function.Injective e) {o : Option V} {l : L} :
    relabel e o = some l ↔ o = some (e l) := by
  classical
  cases o with
  | none => simp [relabel]
  | some v =>
    simp only [relabel, Option.bind_some, Option.some.injEq]
    by_cases h : ∃ m, e m = v
    · rw [dite_eq_left_of_eq_true (eq_true h), Option.some.injEq]
      constructor
      · rintro rfl
        exact h.choose_spec.symm
      · intro hv
        exact hinj (h.choose_spec.trans hv)
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      constructor
      · intro hc
        exact absurd hc (by simp)
      · intro hv
        exact absurd ⟨l, hv.symm⟩ h

omit D in
/-- The stopped trajectory, relabelled by the local vertices. -/
noncomputable def stoppedLocal {L V : Type u} (S : Set V) (e : L → V) (γ : Trajectory V) : Trajectory L :=
  fun t => relabel e (walkStoppedAt S t γ)

omit [Nontrivial V] [Countable V'] [Nontrivial V'] D in
lemma measurable_stoppedLocal (S : Set V) (e : L → V) : Measurable (stoppedLocal S e) := by
  refine measurable_pi_iff.2 fun t => ?_
  have hr : Measurable (relabel e : Option V → Option L) := fun _ _ => trivial
  exact hr.comp (measurable_stoppedAt S t)

/-- **Paper Lemma 2.22**: the laws of the stopped trajectories on the cylinder σ-algebra agree. -/
theorem LocalWalks.map_stoppedLocal_eq (z : L) :
    (𝓧.law (e z)).map (stoppedLocal (e '' W) e) = (𝓧'.law (e' z)).map (stoppedLocal (e' '' W) e') := by
  have hinj := D.iso.inj
  have hinj' := D.iso.inj'
  have : Countable L := hinj.countable
  have hm := measurable_stoppedLocal (e '' W) e
  have hm' := measurable_stoppedLocal (e' '' W) e'
  refine ext_of_generate_finite (vertexCylinders L) generateFrom_vertexCylinders isPiSystem_vertexCylinders ?_ ?_
  rotate_left
  · rw [Measure.map_apply hm MeasurableSet.univ, Measure.map_apply hm' MeasurableSet.univ, preimage_univ, preimage_univ,
      measure_univ, measure_univ]
  rintro _ ⟨I, g, rfl⟩
  rw [Measure.map_apply hm (measurableSet_vertexCylinder I g), Measure.map_apply hm' (measurableSet_vertexCylinder I g)]
  have h1 : stoppedLocal (e '' W) e ⁻¹' vertexCylinder I g = stoppedEvent (e '' W) e I g := by
    ext γ
    simp only [mem_preimage, vertexCylinder, mem_ofPred_eq, stoppedEvent, stoppedLocal, relabel_eq_some_iff hinj]
  have h2 : stoppedLocal (e' '' W) e' ⁻¹' vertexCylinder I g = stoppedEvent (e' '' W) e' I g := by
    ext γ
    simp only [mem_preimage, vertexCylinder, mem_ofPred_eq, stoppedEvent, stoppedLocal, relabel_eq_some_iff hinj']
  rw [h1, h2]
  exact D.law_stoppedEvent_local I g z

end Local

end ParameterizedWalk
