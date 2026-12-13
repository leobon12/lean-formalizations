import SmallParameterAllDim.Conformal.InternalLimsup
import SmallParameterAllDim.Conformal.SmallScale.Theta
import HigherDimLQGMetric.Select.Internal
import HigherDimLQGMetric.Sec4.Lemma41Uniform

/-!
# Exhausting a domain from inside, uniformly over normalized fields (packet C9)

For an open `A` let `exhaustSet A m = {x | d(x, Aᶜ) > 1/(m+1)}` (open, closure inside `A`, increasing, eventually
containing every compact subset of `A`). For a compact `K ⊆ A`:

* **deterministic** (`eventually_internal_exhaust_le`, from PR-C8's `internal_limsup_le_core` with a constant sequence of
  metrics): for a continuous length metric `X`, eventually `X(u, v; exhaustSet A m) ≤ X(u, v; A) + ε` for all `u, v ∈ K`;
* **uniform in law** (`exists_exhaust_prob`): there is `m` with `K ⊆ exhaustSet A m` such that, for **every** normalized
  whole-space LGF `h` (on any probability space), `P(∃ u, v ∈ K : D_h(u, v; exhaustSet A m) > D_h(u, v; A) + δ) < η`.
  All normalized LGFs have the one law `normLGFLaw d` (HDM `l9b_map_eq_normLGFLaw`); the event is measured through a
  countable dense subset of `K` and the measurable chain version `chainInf` of the internal metric (HDM
  `internal_eq_chainInf`).

This replaces [C]'s appeal to Lemma 3.3 for the passage from `B ⋐ A` to `A` in Prop 3.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- the inner exhaustion `{x | d(x, Aᶜ) > 1/(m+1)}` -/
def exhaustSet (A : Set (Rd d)) (m : ℕ) : Set (Rd d) := (cthickening (1 / ((m : ℝ) + 1)) Aᶜ)ᶜ

theorem isOpen_exhaustSet (A : Set (Rd d)) (m : ℕ) : IsOpen (exhaustSet A m) :=
  isClosed_cthickening.isOpen_compl

theorem closure_exhaustSet_subset (A : Set (Rd d)) (m : ℕ) : closure (exhaustSet A m) ⊆ A := by
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have h1 : closure (exhaustSet A m) ⊆ (thickening (1 / ((m : ℝ) + 1)) Aᶜ)ᶜ :=
    closure_minimal (compl_subset_compl.2 (thickening_subset_cthickening _ _)) isOpen_thickening.isClosed_compl
  intro x hx
  by_contra hxA
  exact h1 hx (self_subset_thickening hpos _ hxA)

theorem exhaustSet_subset (A : Set (Rd d)) (m : ℕ) : exhaustSet A m ⊆ A :=
  subset_closure.trans (closure_exhaustSet_subset A m)

theorem exhaustSet_mono (A : Set (Rd d)) : Monotone (exhaustSet A) := by
  intro m m' hmm'
  apply compl_subset_compl.2
  apply cthickening_mono
  exact one_div_le_one_div_of_le (by positivity) (by
    have : (m : ℝ) ≤ m' := by exact_mod_cast hmm'
    linarith)

theorem eventually_subset_exhaustSet {A : Set (Rd d)} (hA : IsOpen A) {L : Set (Rd d)} (hL : IsCompact L)
    (hLA : L ⊆ A) : ∀ᶠ m in atTop, L ⊆ exhaustSet A m := by
  obtain ⟨δ, hδ, hδA⟩ := hL.exists_thickening_subset_open hA hLA
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop m₀] with m hm x hx hxc
  have h1 : 1 / ((m : ℝ) + 1) < δ :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by
      have : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
      linarith)) hm₀
  have h2 : x ∈ thickening δ Aᶜ := cthickening_subset_thickening' hδ h1 _ hxc
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 h2
  exact hy (hδA (mem_thickening_iff.2 ⟨x, hx, by rwa [dist_comm]⟩))

/-- **Deterministic exhaustion**, uniformly on `K × K`. -/
theorem eventually_internal_exhaust_le (X : ContMetric d) (hX : X.IsLength) {A K : Set (Rd d)} (hA : IsOpen A)
    (hK : IsCompact K) (hKA : K ⊆ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ u ∈ K, ∀ v ∈ K, X.internal (exhaustSet A m) u v ≤ X.internal A u v + ENNReal.ofReal ε := by
  have hconv : TendstoLocallyUniformlyOn (fun _ : ℕ => ⇑X.1) ⇑X.1 atTop (A ×ˢ A) :=
    fun u hu _ _ => ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩
  have hψ : TendstoUniformlyOn (fun _ : ℕ => (id : Rd d → Rd d)) id atTop K :=
    Metric.tendstoUniformlyOn_iff.2 fun e he => Eventually.of_forall fun _ x _ => by simpa using he
  exact internal_limsup_le_core (fun _ => X) X (fun _ => hX) hX hA hconv (exhaustSet A)
    (fun L hL hLA => eventually_subset_exhaustSet hA hL hLA) hK id continuousOn_id (fun _ hu => hKA hu)
    (fun _ => id) hψ hε

/-- From a dense subset of `K` to `K`, by continuity of internal metrics on open sets. -/
theorem forall_internal_le_of_dense (X : ContMetric d) (hX : X.IsLength) {U V K Kc : Set (Rd d)} (hU : IsOpen U)
    (hV : IsOpen V) (hK : IsCompact K) (hKU : K ⊆ U) (hKV : K ⊆ V) (hKcK : Kc ⊆ K) (hKKc : K ⊆ closure Kc)
    {c : ℝ≥0∞} (h : ∀ u ∈ Kc, ∀ v ∈ Kc, X.internal U u v ≤ X.internal V u v + c) :
    ∀ u ∈ K, ∀ v ∈ K, X.internal U u v ≤ X.internal V u v + c := by
  have hs : IsClosed (K ×ˢ K) := hK.isClosed.prod hK.isClosed
  have hF : ContinuousOn (fun p : Rd d × Rd d => (X.internal U p.1 p.2, X.internal V p.1 p.2 + c)) (K ×ˢ K) :=
    ((ContMetric.continuousOn_internal X hX hU).mono (prod_mono hKU hKU)).prodMk
      (((ContMetric.continuousOn_internal X hX hV).mono (prod_mono hKV hKV)).add continuousOn_const)
  have hC := hF.preimage_isClosed_of_isClosed hs
    (isClosed_le continuous_fst continuous_snd : IsClosed {q : ℝ≥0∞ × ℝ≥0∞ | q.1 ≤ q.2})
  have hsub : Kc ×ˢ Kc ⊆ K ×ˢ K ∩ (fun p : Rd d × Rd d => (X.internal U p.1 p.2, X.internal V p.1 p.2 + c)) ⁻¹'
      {q : ℝ≥0∞ × ℝ≥0∞ | q.1 ≤ q.2} := fun p hp => ⟨prod_mono hKcK hKcK hp, h p.1 hp.1 p.2 hp.2⟩
  have hcl := closure_minimal hsub hC
  rw [closure_prod_eq] at hcl
  intro u hu v hv
  exact (hcl (mk_mem_prod (hKKc hu) (hKKc hv))).2

variable {ξ Q : ℝ} {D : DistRd d → ContMetric d}

/-- **Uniform exhaustion in law**: one `m` works for every normalized whole-space LGF. -/
theorem exists_exhaust_prob (hd : 2 ≤ d) (hD : IsStrongExpMetric d ξ Q D) {A K : Set (Rd d)} (hA : IsOpen A)
    (hK : IsCompact K) (hKA : K ⊆ A) {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ m : ℕ, K ⊆ exhaustSet A m ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {h : Ω → DistRd d}, IsNormalizedLGF h P →
      P {ω | ¬ ∀ u ∈ K, ∀ v ∈ K,
        (D (h ω)).internal (exhaustSet A m) u v ≤ (D (h ω)).internal A u v + ENNReal.ofReal δ} < η := by
  have := l9b_normLGFLaw_prob hd
  obtain ⟨Kc, hKcc, hKcK, hKKc⟩ := TopologicalSpace.exists_countable_dense_subset K
  -- the measurable countable events
  obtain ⟨S', hS'def⟩ : ∃ S' : ℕ → Set (DistRd d), S' = fun m => {x | ¬ ∀ u ∈ Kc, ∀ v ∈ Kc,
      (D x).chainInf (exhaustSet A m) u v ≤ (D x).chainInf A u v + ENNReal.ofReal (δ / 2)} := ⟨_, rfl⟩
  have hmc : ∀ (U : Set (Rd d)) (u v : Rd d), Measurable fun x : DistRd d => (D x).chainInf U u v := fun U u v =>
    (ContMetric.measurable_chainInf U).comp
      (hD.measurable.prodMk (measurable_const : Measurable fun _ : DistRd d => ((u, v) : Rd d × Rd d)))
  have hS'm : ∀ m, MeasurableSet (S' m) := by
    intro m
    have e : S' m = ⋃ u ∈ Kc, ⋃ v ∈ Kc, {x : DistRd d | ¬ (D x).chainInf (exhaustSet A m) u v ≤
        (D x).chainInf A u v + ENNReal.ofReal (δ / 2)} := by
      rw [hS'def]
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, not_forall, exists_prop]
    rw [e]
    exact MeasurableSet.biUnion hKcc fun u _ => MeasurableSet.biUnion hKcc fun v _ =>
      (measurableSet_le (hmc _ u v) ((hmc A u v).add_const _)).compl
  obtain ⟨S'', hS''def⟩ : ∃ S'' : ℕ → Set (DistRd d), S'' = fun m => ⋃ m' ≥ m, S' m' := ⟨_, rfl⟩
  have hS''m : ∀ m, MeasurableSet (S'' m) := fun m => by
    rw [hS''def]; exact MeasurableSet.iUnion fun m' => MeasurableSet.iUnion fun _ => hS'm m'
  have hanti : Antitone S'' := fun m m' hmm' x hx => by
    rw [hS''def] at hx ⊢
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨k, hk, hxk⟩ := hx
    exact ⟨k, hmm'.trans hk, hxk⟩
  -- the length set is of full `normLGFLaw` measure
  have hlen : ∀ᵐ x ∂(normLGFLaw d), (D x).IsLength :=
    hD.length (normLGFLaw d) id (l9b_normLGFLaw_normalized hd).1.isLGFPlusCont
  have hnull : normLGFLaw d (⋂ m, S'' m) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hlen)
    simp only [mem_ofPred_eq]
    intro hxl
    have hev := eventually_internal_exhaust_le (D x) hxl hA hK hKA (half_pos hδ)
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hev.and (eventually_subset_exhaustSet hA hK hKA))
    have hx' := mem_iInter.1 hx m₀
    rw [hS''def] at hx'
    simp only [mem_iUnion] at hx'
    obtain ⟨k, hk, hxk⟩ := hx'
    rw [hS'def] at hxk
    apply hxk
    intro u hu v hv
    rw [← ContMetric.internal_eq_chainInf _ hxl (isOpen_exhaustSet A k),
      ← ContMetric.internal_eq_chainInf _ hxl hA]
    exact (hm₀ k hk).1 u (hKcK hu) v (hKcK hv)
  obtain ⟨m₁, hm₁⟩ := exists_measure_lt_of_antitone (normLGFLaw d) hS''m hanti hnull hη
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1 (eventually_subset_exhaustSet hA hK hKA)
  refine ⟨max m₁ m₂, hm₂ _ (le_max_right _ _), ?_⟩
  intro Ω _ P _ h hh
  set m := max m₁ m₂
  have hKm : K ⊆ exhaustSet A m := hm₂ _ (le_max_right _ _)
  have hincl : {ω | ¬ ∀ u ∈ K, ∀ v ∈ K,
      (D (h ω)).internal (exhaustSet A m) u v ≤ (D (h ω)).internal A u v + ENNReal.ofReal δ} ≤ᵐ[P]
      h ⁻¹' S'' m₁ := by
    filter_upwards [hD.length P h hh.1.isLGFPlusCont] with ω hl hbad
    have hω : h ω ∈ S' m := by
      rw [hS'def]
      intro hgood
      apply hbad
      have h1 : ∀ u ∈ Kc, ∀ v ∈ Kc, (D (h ω)).internal (exhaustSet A m) u v ≤
          (D (h ω)).internal A u v + ENNReal.ofReal (δ / 2) := by
        intro u hu v hv
        rw [ContMetric.internal_eq_chainInf _ hl (isOpen_exhaustSet A m),
          ContMetric.internal_eq_chainInf _ hl hA]
        exact hgood u hu v hv
      have h2 := forall_internal_le_of_dense (D (h ω)) hl (isOpen_exhaustSet A m) hA hK hKm hKA hKcK hKKc h1
      intro u hu v hv
      refine (h2 u hu v hv).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith)))
    show h ω ∈ S'' m₁
    rw [hS''def]
    simp only [mem_iUnion]
    exact ⟨m, le_max_left _ _, hω⟩
  calc P _ ≤ P (h ⁻¹' S'' m₁) := measure_mono_ae hincl
    _ ≤ normLGFLaw d (S'' m₁) := l9b_preimage_le_normLGFLaw hd hh _
    _ < η := hm₁

end SmallParameterAllDim.Mob
