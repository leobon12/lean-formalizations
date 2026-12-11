import ParameterizedWalk.Walk.LaplaceTransform

/-!
# The continuous-time walk does not skip over a separating set

The continuous-time forms of Paper Lemma 2.21:

* `ae_notMem_of_lt_hitT_of_separates`: if every path from `z` to `C` meets `A'`, then a.s. `X_t ∉ C` for `t` before the hitting
  time of `A'`;
* `ae_mem_of_lt_hitT_outerBoundary`: property (W4) of blueprint §6: for `z ∈ A` and `t < T_{∂A}`, `X_t ∈ A ∪ {∞}`.

The event is not measurable for the cylinder σ-field. By right continuity it contains the measurable event `noSkipEvent`, which
looks only at dyadic times, and the latter transfers between reflected walks by uniqueness in law.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

universe u

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.IndexSet ReflectedWalk.MarkovChain

section Dyadic

lemma exists_dyadicTime_mem_Ioo {a b : ℝ≥0} (hab : a < b) : ∃ k j, a < dyadicTime k j ∧ dyadicTime k j < b := by
  have hpos : 0 < b - a := tsub_pos_of_lt hab
  have hpow0 : Tendsto (fun k : ℕ => (2⁻¹ : ℝ≥0) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one zero_le (by norm_num [NNReal.inv_lt_one_iff])
  obtain ⟨k, hk⟩ := (hpow0.eventually (gt_mem_nhds hpos)).exists
  have h2 : (0 : ℝ≥0) < 2 ^ k := by positivity
  refine ⟨k, ⌊a * 2 ^ k⌋₊ + 1, ?_, ?_⟩
  · rw [dyadicTime, lt_div_iff₀ h2]
    exact_mod_cast Nat.lt_floor_add_one (a * 2 ^ k)
  · rw [dyadicTime, div_lt_iff₀ h2]
    have hfl : ((⌊a * 2 ^ k⌋₊ : ℕ) : ℝ≥0) ≤ a * 2 ^ k := Nat.floor_le zero_le
    have hbk : a * 2 ^ k + 1 < b * 2 ^ k := by
      have h1 : (2⁻¹ : ℝ≥0) ^ k * 2 ^ k = 1 := by
        rw [inv_pow, inv_mul_cancel₀ h2.ne']
      have hlt : a + (2⁻¹ : ℝ≥0) ^ k < b := by
        rw [add_comm]
        exact lt_tsub_iff_right.mp hk
      calc a * 2 ^ k + 1 = (a + (2⁻¹ : ℝ≥0) ^ k) * 2 ^ k := by rw [add_mul, h1]
        _ < b * 2 ^ k := mul_lt_mul_of_pos_right hlt h2
    push_cast
    exact lt_of_le_of_lt (by gcongr) hbk

end Dyadic

section Event

variable {V : Type u}

/-- The event that the path does not visit `C` at a dyadic time, unless it has visited `A'` at a dyadic time before or at the
same time. -/
def noSkipEvent (A' C : Set V) : Set (Trajectory V) :=
  {γ | ∀ k j, (∀ k' j', dyadicTime k' j' ≤ dyadicTime k j → γ (dyadicTime k' j') ∉ some '' A') →
    γ (dyadicTime k j) ∉ some '' C}

lemma measurableSet_noSkipEvent [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] (A' C : Set V) :
    MeasurableSet (noSkipEvent A' C) := by
  have hmem : ∀ (S : Set V) (t : ℝ≥0), MeasurableSet {γ : Trajectory V | γ t ∈ some '' S} := fun S t =>
    (measurable_pi_apply t) (Set.to_countable (some '' S)).measurableSet
  have hset : noSkipEvent A' C = ⋂ k, ⋂ j, ((⋂ k', ⋂ j', ⋂ (_ : dyadicTime k' j' ≤ dyadicTime k j),
      {γ : Trajectory V | γ (dyadicTime k' j') ∈ some '' A'}ᶜ)ᶜ ∪
        {γ : Trajectory V | γ (dyadicTime k j) ∈ some '' C}ᶜ) := by
    ext γ
    simp only [noSkipEvent, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, not_forall]
    constructor
    · intro h k j
      by_cases hc : ∀ k' j', dyadicTime k' j' ≤ dyadicTime k j → γ (dyadicTime k' j') ∉ some '' A'
      · exact Or.inr (h k j hc)
      · left
        push Not at hc
        obtain ⟨k', j', hle, hm⟩ := hc
        exact ⟨k', j', hle, not_not.mpr hm⟩
    · intro h k j hc
      rcases h k j with ⟨k', j', hle, hm⟩ | h'
      · exact absurd (hc k' j' hle) hm
      · exact h'
  rw [hset]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun j => MeasurableSet.union ?_ (hmem C _).compl
  refine MeasurableSet.compl ?_
  refine MeasurableSet.iInter fun k' => MeasurableSet.iInter fun j' => MeasurableSet.iInter fun _ => (hmem A' _).compl

/-- On a right-continuous path, `noSkipEvent` gives the statement for all times. -/
lemma notMem_of_lt_hitT_of_mem_noSkipEvent {A' C : Set V} {γ : Trajectory V} (hγ : γ ∈ noSkipEvent A' C)
    (hrc : ∀ t : ℝ≥0, (∃ x : V, γ t = some x) → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Set.Ico t (t + ε), γ s = γ t) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < hitT A' γ) : γ t ∉ some '' C := by
  rintro ⟨y, hy, hyv⟩
  obtain ⟨ε, hε, hconst⟩ := hrc t ⟨y, hyv.symm⟩
  -- a dyadic time after `t`, still before the hitting time
  obtain ⟨b, htb, hbT⟩ : ∃ b : ℝ≥0, t < b ∧ (b : WithTop ℝ≥0) ≤ hitT A' γ ∧ b ≤ t + ε := by
    induction hT : hitT A' γ using WithTop.recTopCoe with
    | top => exact ⟨t + ε, lt_add_of_pos_right _ hε, le_top, le_rfl⟩
    | coe T =>
      rw [hT] at ht
      have htT : t < T := WithTop.coe_lt_coe.1 ht
      refine ⟨min T (t + ε), lt_min htT (lt_add_of_pos_right _ hε), ?_, min_le_right _ _⟩
      exact WithTop.coe_le_coe.2 (min_le_left _ _)
  obtain ⟨hbT, hbε⟩ := hbT
  obtain ⟨k, j, hq1, hq2⟩ := exists_dyadicTime_mem_Ioo htb
  refine hγ k j (fun k' j' hle hm => ?_) ⟨y, hy, ?_⟩
  · have hlt : ((dyadicTime k' j' : ℝ≥0) : WithTop ℝ≥0) < hitT A' γ :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.2 (lt_of_le_of_lt hle hq2)) hbT
    exact notMem_of_lt_hittingAfter hlt zero_le hm
  · rw [hconst _ ⟨hq1.le, hq2.trans_le hbε⟩, hyv]

end Event

section Construction

variable {V : Type u} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  {G : ConductanceGraph V} (E : G.Exhaustion) (hG : G.toSimpleGraph.Connected) {w : V → ℝ}

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V] in
/-- The deterministic core: on one sample with `Ξ_{A'} ⊆ Ξ_C`, the process is in `noSkipEvent A' C`. -/
lemma X_mem_noSkipEvent {Gs : ℕ → Set V} {Y : ℕ → ℕ → V} {e : (ℕ →₀ ℕ) → ℝ} (h : Consistent Gs Y)
    (hGs : Monotone Gs) (hcov : ∀ x, ∃ n, x ∈ Gs n) (hsm : HoldingTimesSummable Gs Y w e) (he : ∀ a, 0 < e a)
    (hw : ∀ x, 0 < w x) {A' C : Set V} (hsub : xiBefore Gs Y A' ⊆ xiBefore Gs Y C) :
    (fun t => X Gs Y w e t) ∈ noSkipEvent A' C := by
  intro k j hno hmem
  obtain ⟨y, hy, hyv⟩ := hmem
  set q := dyadicTime k j with hq
  have hyv' : X Gs Y w e q = some y := hyv.symm
  obtain ⟨η, hη⟩ : ∃ η, InInterval Gs Y w e η q := by
    by_contra hcon
    rw [(X_eq_none_iff Gs Y w e q).mpr hcon] at hyv'
    exact absurd hyv' (by simp)
  rw [h.X_eq_of_inInterval Gs Y w e hGs hcov hη] at hyv'
  have hYη : Yxi Gs Y η = y := Option.some.inj hyv'
  have hηC : η ∉ xiBefore Gs Y C := fun hmem => hmem.2 η hη.1 le_rfl (hYη ▸ hy)
  have hηA' : η ∉ xiBefore Gs Y A' := fun hmem => hηC (hsub hmem)
  obtain ⟨ζ, hζ, hle, hζA'⟩ : ∃ ζ, Realized Gs Y ζ ∧ toLex ζ ≤ toLex η ∧ Yxi Gs Y ζ ∈ A' := by
    by_contra hcon
    push Not at hcon
    exact hηA' ⟨hη.1, fun c hc hcle => hcon c hc hcle⟩
  have hζτ : tau Gs Y w e ζ ≤ q := (tau_mono Gs Y w e hle).trans hη.2.1
  have hζfin : tau Gs Y w e ζ ≠ ⊤ := (hsm.2 ζ hζ).ne
  have hζsucc : tau Gs Y w e ζ < tau Gs Y w e (succ Gs Y ζ) := by
    rw [PathProperties.tau_succ Gs Y w e h hGs hcov hζ]
    exact ENNReal.lt_add_right hζfin (Existence.holding_pos Gs Y w e hw (he _)).ne'
  -- a dyadic time in the holding interval of `ζ`, at most `q`
  have hrq : ∃ k' j', tau Gs Y w e ζ ≤ dyadicTime k' j' ∧ dyadicTime k' j' ≤ q ∧
      ((dyadicTime k' j' : ℝ≥0) : ℝ≥0∞) < tau Gs Y w e (succ Gs Y ζ) := by
    have hsuccq : ζ = η ∨ tau Gs Y w e (succ Gs Y ζ) ≤ q := by
      rcases hle.lt_or_eq with hlt | heq
      · exact Or.inr ((h.tau_succ_le Gs Y w e hGs hcov hζ hη.1 hlt).trans hη.2.1)
      · exact Or.inl (toLex_inj.mp heq)
    set a : ℝ≥0 := (tau Gs Y w e ζ).toNNReal with ha
    have haval : (a : ℝ≥0∞) = tau Gs Y w e ζ := ENNReal.coe_toNNReal hζfin
    rw [← haval] at hζτ hζsucc
    rcases eq_or_lt_of_le (ENNReal.coe_le_coe.1 hζτ) with haq | haq
    · refine ⟨k, j, ?_, le_rfl, ?_⟩
      · rw [← haval, ← hq]
        exact ENNReal.coe_le_coe.2 haq.le
      · rw [← hq, ← haq]
        exact hζsucc
    · have hbex : ∃ b : ℝ≥0, a < b ∧ b ≤ q ∧ (b : ℝ≥0∞) ≤ tau Gs Y w e (succ Gs Y ζ) := by
        rcases hsuccq with heq | hsq
        · have hsucc' : (q : ℝ≥0∞) < tau Gs Y w e (succ Gs Y ζ) := by
            rw [heq]
            exact hη.2.2
          exact ⟨q, haq, le_rfl, hsucc'.le⟩
        · have hfin : tau Gs Y w e (succ Gs Y ζ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hsq
          refine ⟨(tau Gs Y w e (succ Gs Y ζ)).toNNReal, ?_, ?_, ?_⟩
          · rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hfin]
            exact hζsucc
          · rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
            exact hsq
          · rw [ENNReal.coe_toNNReal hfin]
      obtain ⟨b, hab, hbq, hbs⟩ := hbex
      obtain ⟨k', j', h1, h2⟩ := exists_dyadicTime_mem_Ioo hab
      refine ⟨k', j', ?_, h2.le.trans hbq, lt_of_lt_of_le (ENNReal.coe_lt_coe.2 h2) hbs⟩
      rw [← haval]
      exact ENNReal.coe_le_coe.2 h1.le
  obtain ⟨k', j', h1, h2, h3⟩ := hrq
  refine hno k' j' h2 ⟨Yxi Gs Y ζ, hζA', ?_⟩
  exact (h.X_eq_of_inInterval Gs Y w e hGs hcov (t := dyadicTime k' j') ⟨hζ, h1, h3⟩).symm

/-- `noSkipEvent` holds a.s. for the construction of [GS25], if a.s. `Ξ_{A'} ⊆ Ξ_C` for the coupling. -/
theorem ae_trajectory_mem_noSkipEvent (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x) {z : V}
    {A' C : Set V}
    (hsub : ∀ᵐ Y ∂E.coupling hG (E.nz z) z, xiBefore (E.levelSets (E.nz z)) Y A' ⊆ xiBefore (E.levelSets (E.nz z)) Y C) :
    ∀ᵐ p ∂Existence.sampleLaw E hG z, (Existence.processFamily E hG w).trajectory p ∈ noSkipEvent A' C := by
  have hsub' : ∀ᵐ p ∂Existence.sampleLaw E hG z,
      xiBefore (E.levelSets (E.nz z)) p.1 A' ⊆ xiBefore (E.levelSets (E.nz z)) p.1 C :=
    Existence.sampleLaw_ae_fst E hG hsub
  filter_upwards [Existence.sampleLaw_ae_consistent E hG z, Existence.sampleLaw_ae_start E hG z,
    Existence.sampleLaw_ae_pos E hG z, sampleLaw_ae_holdingTimesSummable E hG hw hsum z, hsub'] with p hc h0 hpos hs hp
  have hX := X_mem_noSkipEvent hc (E.levelSets_mono _) (E.exists_mem_levelSets _) hs hpos hw hp
  have heq : (Existence.processFamily E hG w).trajectory p = fun t => X (E.levelSets (E.nz z)) p.1 w p.2 t := by
    funext t
    exact Existence.process_eq E w (h0 0) hc t
  rw [heq]
  exact hX

end Construction

section Family

variable {V : Type u} [Countable V] [Nontrivial V] {G : ConductanceGraph V} (hG : G.toSimpleGraph.Connected)
  {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

include hG in
/-- **Paper Lemma 2.21 in continuous time.** If every path from `z` to `C` meets `A'`, then for every reflected walk with a rate
`w > 0`, `∑ π/w < ∞`, a.s. `X_t ∉ C` for all `t` before the hitting time of `A'`. -/
theorem ae_notMem_of_lt_hitT_of_separates (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x)
    (h : IsReflectedWalk G w hmin 𝓧) {A' C : Set V} {z : V}
    (hsep : ∀ y ∈ C, ∀ q : G.toSimpleGraph.Walk z y, ∃ u ∈ q.support, u ∈ A') :
    ∀ᵐ ω ∂𝓧.P z, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < hitT A' (𝓧.trajectory ω) → 𝓧.trajectory ω t ∉ some '' C := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  obtain ⟨E⟩ := Existence.exists_exhaustion hG
  have hrw := isReflectedWalk_processFamily E hG hmin hw hsum
  have hcon := ae_trajectory_mem_noSkipEvent E hG hw hsum (z := z) (A' := A') (C := C)
    (coupling_ae_xiBefore_subset_of_separates hG E hsep (E.nz z))
  have hid := identDistrib_of_isReflectedWalk hG hw hrw h z
  have hmeas := measurableSet_noSkipEvent (V := V) A' C
  have hX : ∀ᵐ ω ∂𝓧.P z, 𝓧.trajectory ω ∈ noSkipEvent A' C := by
    have h1 : ((Existence.processFamily E hG w).P z)
        ((Existence.processFamily E hG w).trajectory ⁻¹' noSkipEvent A' C) = 1 :=
      (mem_ae_iff_prob_eq_one ((measurable_pi_iff.mpr (Existence.processFamily E hG w).measurable_X) hmeas)).1 hcon
    have h2 := hid.measure_mem_eq hmeas
    rw [h1] at h2
    exact (mem_ae_iff_prob_eq_one ((measurable_pi_iff.mpr 𝓧.measurable_X) hmeas)).2 h2
  obtain ⟨-, -, hrc, -, -, -, -, -⟩ := h z
  filter_upwards [hX, hrc] with ω hω hrcω t ht
  exact notMem_of_lt_hitT_of_mem_noSkipEvent hω hrcω ht

include hG in
/-- **Property (W4) of blueprint §6** (Paper (2.52) in continuous time). For `z ∈ A`, a.s. `X_t ∈ A ∪ {∞}` for all `t` before the
hitting time of the outer boundary `∂A`. -/
theorem ae_mem_of_lt_hitT_outerBoundary (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x)
    (h : IsReflectedWalk G w hmin 𝓧) {A : Set V} {z : V} (hz : z ∈ A) :
    ∀ᵐ ω ∂𝓧.P z, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < hitT (outerBoundary G A) (𝓧.trajectory ω) →
      𝓧.trajectory ω t = none ∨ ∃ y ∈ A, 𝓧.trajectory ω t = some y := by
  filter_upwards [ae_notMem_of_lt_hitT_of_separates hG hw hsum h (A' := outerBoundary G A) (C := Aᶜ) (z := z)
    (fun y hy q => exists_mem_support_outerBoundary q hz hy)] with ω hω t ht
  cases hγ : 𝓧.trajectory ω t with
  | none => exact Or.inl rfl
  | some y =>
    refine Or.inr ⟨y, ?_, rfl⟩
    by_contra hy
    exact hω t ht ⟨y, hy, hγ.symm⟩

end Family

end ParameterizedWalk
