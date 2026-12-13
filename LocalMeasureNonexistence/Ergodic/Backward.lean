import LocalMeasureNonexistence.Ergodic.Skew
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Packet ERG-BACK: invariant sets of the skew product are future-measurable

Source: `source/higher-dimensional-local-measure-nonexistence.txt` l. 582–597 (Appendix A, second paragraph).
Blueprint node A19 (`blueprint/LM-A.md` §5 step 5); graph nodes `LM:lem3.1#appA-future` (contract `lm.lem3.1#appA-future` v1),
`ext:martingale-convergence`, `ext:conservative-recurrence`.

Route (as LM-A §5 step 5, with one simplification: no σ-finite conditional expectations at all). Let `T⁻¹A = A`.
* Work on the PROBABILITY space `(Ω × ℝ, P ⊗ N(0,1))`, which has the same null sets as `ν = P ⊗ dc`. The
  filtration `𝒢_n = σ((ω_k)_{k ≥ −n}, c)` increases to the full σ-algebra.
* Splice: the map `(x, ω'') ↦ (ω'' on {k < −n}, x.1 on {k ≥ −n}, x.2)` sends `(P ⊗ γ) ⊗ P` to `P ⊗ γ`
  (`eq_infinitePi` on boxes). Hence `E[1_A | 𝒢_n](x) = p_n(x) := P{ω'' : splice_n(ω'', x) ∈ A}`.
* Invariance: `p_n = p_0 ∘ T^{−n}` pointwise (the iterate of `T⁻¹` turns `splice_n` into `splice_0` and the inverse
  shift preserves `P`).
* Lévy upward (`Integrable.tendsto_ae_condExp`, finite measure): `p_0(T^{−n} x) → 1_A(x)` a.e.
* Backward conservativity (ERG-CONS) and Halmos recurrence (`Conservative.ae_mem_imp_frequently_image_mem`): the sets
  `{ε < p_0 < 1 − ε}` are null, so `p_0 ∈ {0, 1}` a.e.
* `A' := {p_0 = 1}` is future-measurable, and the splice identity at `n = 0` (with `s = A'` and `s = univ`) gives
  `P⊗γ(A ∩ A') = P⊗γ(A') = P⊗γ(A)`, hence `A =ᵐ A'`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal

namespace LocalMeasureNonexistence.Ergodic

universe u

/-! ### The two external nodes, bound to Mathlib -/

/-- Graph node `ext:martingale-convergence` (contract `lm.ext:martingale-convergence` v1, Lévy's upward theorem,
`external:textbook#levy-upward`; used at LM l. 588 and l. 601): on a finite measure space, for an increasing filtration
`(𝒢_n)` and integrable `f`, `E[f | 𝒢_n] → E[f | σ(⋃ 𝒢_n)]` almost everywhere. Mathlib's
`MeasureTheory.Integrable.tendsto_ae_condExp` plus the tower property. -/
theorem ae_tendsto_condExp_iSup {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ m0) (f : Ω → ℝ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (μ[f | ℱ n]) x) atTop (𝓝 ((μ[f | ⨆ n, ℱ n]) x)) := by
  have hle : (⨆ n, ℱ n) ≤ m0 := iSup_le ℱ.le
  have h := (integrable_condExp (m := ⨆ n, ℱ n) (μ := μ) (f := f)).tendsto_ae_condExp (ℱ := ℱ)
    stronglyMeasurable_condExp
  have htower : ∀ n, μ[μ[f | ⨆ n, ℱ n] | ℱ n] =ᵐ[μ] μ[f | ℱ n] := fun n =>
    condExp_condExp_of_le (le_iSup (fun n => ℱ n) n) hle
  filter_upwards [h, ae_all_iff.2 htower] with x hx hx'
  simpa only [hx'] using hx

/-- Graph node `ext:conservative-recurrence` (contract `lm.ext:conservative-recurrence` v1, Halmos recurrence,
`external:textbook#halmos-recurrence`; used at LM l. 299–300, 589, 603): for a conservative map, almost every point
of a measurable set returns to it infinitely often. Mathlib's `Conservative.ae_mem_imp_frequently_image_mem`. -/
theorem ae_frequently_mem_of_conservative {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → α}
    (hf : Conservative f ν) {s : Set α} (hs : MeasurableSet s) :
    ∀ᵐ x ∂ν, x ∈ s → ∃ᶠ n in atTop, f^[n] x ∈ s :=
  hf.ae_mem_imp_frequently_image_mem hs.nullMeasurableSet

namespace Backward

variable {E : Type u} [MeasurableSpace E]

/-! ### Splicing a past onto a future -/

/-- `splice n ω'' ω`: the coordinates `k ≥ −n` of `ω`, the coordinates `k < −n` of `ω''`. -/
def splice (n : ℕ) (ω'' ω : ℤ → E) : ℤ → E := fun k => if -(n : ℤ) ≤ k then ω k else ω'' k

/-- `Ψ_n(x, ω'') = (splice n ω'' x.1, x.2)`. -/
def respl (n : ℕ) (q : ((ℤ → E) × ℝ) × (ℤ → E)) : (ℤ → E) × ℝ := (splice n q.2 q.1.1, q.1.2)

/-- `π_n(x) = ((x.1 (k − n))_{k ∈ ℕ}, x.2)`: the coordinates `k ≥ −n` and the level. -/
def proj (n : ℕ) (x : (ℤ → E) × ℝ) : (ℕ → E) × ℝ := (fun k : ℕ => x.1 ((k : ℤ) - n), x.2)

/-- The path with coordinates `k ≥ −n` read from `u` (as `u (k + n)`) and the others from `ω''`. -/
def extend (n : ℕ) (ω'' : ℤ → E) (u : ℕ → E) : ℤ → E :=
  fun k => if -(n : ℤ) ≤ k then u (k + n).toNat else ω'' k

/-- `𝒢_n = σ((ω_k)_{k ≥ −n}, c)`. -/
def filt (n : ℕ) : MeasurableSpace ((ℤ → E) × ℝ) := MeasurableSpace.comap (proj n) inferInstance

/-- `p_n(x) = P{ω'' : (splice n ω'' x.1, x.2) ∈ A}`, the conditional probability of `A` given `𝒢_n`. -/
def condProb (μ : Measure E) [IsProbabilityMeasure μ] (A : Set ((ℤ → E) × ℝ)) (n : ℕ) (x : (ℤ → E) × ℝ) :
    ℝ≥0∞ :=
  (Measure.infinitePi fun _ : ℤ => μ) (Prod.mk x ⁻¹' (respl n ⁻¹' A))

theorem measurable_splice (n : ℕ) : Measurable (fun p : (ℤ → E) × (ℤ → E) => splice n p.2 p.1) := by
  refine measurable_pi_iff.2 fun k => ?_
  simp only [splice]
  split_ifs
  · exact (measurable_pi_apply k).comp measurable_fst
  · exact (measurable_pi_apply k).comp measurable_snd

theorem measurable_respl (n : ℕ) : Measurable (respl (E := E) n) :=
  ((measurable_splice n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)

theorem measurable_proj (n : ℕ) : Measurable (proj (E := E) n) :=
  (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd

theorem measurable_extend (n : ℕ) : Measurable (fun p : (ℤ → E) × (ℕ → E) => extend n p.1 p.2) := by
  refine measurable_pi_iff.2 fun k => ?_
  simp only [extend]
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact (measurable_pi_apply k).comp measurable_fst

/-- The splice of two independent copies of `μ^{⊗ℤ}` is again `μ^{⊗ℤ}`. -/
theorem measurePreserving_splice (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun p : (ℤ → E) × (ℤ → E) => splice n p.2 p.1)
      ((Measure.infinitePi fun _ : ℤ => μ).prod (Measure.infinitePi fun _ : ℤ => μ))
      (Measure.infinitePi fun _ : ℤ => μ) := by
  classical
  refine ⟨measurable_splice n, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hpre : (fun p : (ℤ → E) × (ℤ → E) => splice n p.2 p.1) ⁻¹' (Set.pi (s : Set ℤ) t) =
      Set.pi ((s.filter fun k => -(n : ℤ) ≤ k : Finset ℤ) : Set ℤ) t ×ˢ
        Set.pi ((s.filter fun k => ¬ -(n : ℤ) ≤ k : Finset ℤ) : Set ℤ) t := by
    ext p
    simp only [mem_preimage, Set.mem_pi, Finset.coe_filter, mem_prod, mem_ofPred_eq, Finset.mem_coe]
    constructor
    · intro h
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · simpa [splice, hk.2] using h k hk.1
      · simpa [splice, hk.2] using h k hk.1
    · rintro ⟨h1, h2⟩ k hk
      by_cases hkn : -(n : ℤ) ≤ k
      · simpa [splice, hkn] using h1 k ⟨hk, hkn⟩
      · simpa [splice, hkn] using h2 k ⟨hk, hkn⟩
  have hmeas : ∀ s' : Finset ℤ, MeasurableSet (Set.pi (s' : Set ℤ) t) := fun s' =>
    MeasurableSet.pi s'.countable_toSet fun i _ => ht i
  rw [Measure.map_apply (measurable_splice n) (hmeas s), hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ => ht i), Measure.infinitePi_pi _ (fun i _ => ht i),
    Finset.prod_filter_mul_prod_filter_not]

/-- `Ψ_n` sends `(P ⊗ γ) ⊗ P` to `P ⊗ γ`. -/
theorem measurePreserving_respl (μ : Measure E) [IsProbabilityMeasure μ] (γ : Measure ℝ) [SFinite γ] (n : ℕ) :
    MeasurePreserving (respl (E := E) n)
      (((Measure.infinitePi fun _ : ℤ => μ).prod γ).prod (Measure.infinitePi fun _ : ℤ => μ))
      ((Measure.infinitePi fun _ : ℤ => μ).prod γ) := by
  set P := Measure.infinitePi fun _ : ℤ => μ
  have h1 := measurePreserving_prodAssoc P γ P
  have h2 : MeasurePreserving
      (Prod.map (id : (ℤ → E) → ℤ → E) (Prod.swap : ℝ × (ℤ → E) → (ℤ → E) × ℝ))
      (P.prod (γ.prod P)) (P.prod (P.prod γ)) := (MeasurePreserving.id P).prod Measure.measurePreserving_swap
  have h3 := (measurePreserving_prodAssoc P P γ).symm
  have h4 : MeasurePreserving (Prod.map (fun p : (ℤ → E) × (ℤ → E) => splice n p.2 p.1) (id : ℝ → ℝ))
      ((P.prod P).prod γ) (P.prod γ) := (measurePreserving_splice μ n).prod (MeasurePreserving.id γ)
  have h := h4.comp (h3.comp (h2.comp h1))
  convert h using 1
  funext q
  rfl

omit [MeasurableSpace E] in
/-- The coordinates `k ≥ −n` and the level are untouched by the splice. -/
theorem proj_respl (n : ℕ) (x : (ℤ → E) × ℝ) (ω'' : ℤ → E) : proj n (respl n (x, ω'')) = proj n x := by
  refine Prod.ext (funext fun k => ?_) rfl
  simp only [proj, respl, splice]
  rw [ite_eq_left (by omega)]

omit [MeasurableSpace E] in
theorem respl_eq_extend (n : ℕ) (x : (ℤ → E) × ℝ) (ω'' : ℤ → E) :
    respl n (x, ω'') = (extend n ω'' (proj n x).1, (proj n x).2) := by
  refine Prod.ext (funext fun k => ?_) rfl
  simp only [respl, splice, extend, proj]
  split_ifs with hk
  · rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right]
  · rfl

theorem filt_le (n : ℕ) : filt (E := E) n ≤ (inferInstance : MeasurableSpace ((ℤ → E) × ℝ)) :=
  (measurable_proj n).comap_le

theorem mem_respl_iff {n : ℕ} {s : Set ((ℤ → E) × ℝ)} (hs : MeasurableSet[filt n] s) (x : (ℤ → E) × ℝ)
    (ω'' : ℤ → E) : respl n (x, ω'') ∈ s ↔ x ∈ s := by
  obtain ⟨s', -, rfl⟩ := hs
  simp only [mem_preimage, proj_respl]

theorem filt_mono {m n : ℕ} (hmn : m ≤ n) : filt (E := E) m ≤ filt n := by
  have hg : Measurable fun y : (ℕ → E) × ℝ => ((fun k : ℕ => y.1 (k + (n - m))), y.2) :=
    (measurable_pi_iff.2 fun k => (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  have heq : proj (E := E) m =
      (fun y : (ℕ → E) × ℝ => ((fun k : ℕ => y.1 (k + (n - m))), y.2)) ∘ proj n := by
    funext x
    refine Prod.ext (funext fun k => ?_) rfl
    simp only [proj, Function.comp]
    refine congrArg x.1 ?_
    push_cast [Nat.cast_sub hmn]
    ring
  have : Measurable[filt n] (proj (E := E) m) := by
    rw [heq]
    exact hg.comp (comap_measurable _)
  exact this.comap_le

/-- `⨆ n, 𝒢_n` is the full σ-algebra. -/
theorem le_iSup_filt : (inferInstance : MeasurableSpace ((ℤ → E) × ℝ)) ≤ ⨆ n, filt (E := E) n := by
  have hfst : Measurable[⨆ n, filt (E := E) n] (fun x : (ℤ → E) × ℝ => x.1) := by
    refine @measurable_pi_iff _ _ _ (⨆ n, filt (E := E) n) _ _ |>.2 fun k => ?_
    have hk : (fun x : (ℤ → E) × ℝ => x.1 k) = fun x => (proj k.natAbs x).1 (k + k.natAbs).toNat := by
      funext x
      simp only [proj]
      rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right]
    rw [hk]
    exact (((measurable_pi_apply _).comp measurable_fst).comp
      (comap_measurable (proj k.natAbs))).mono (le_iSup (fun n => filt (E := E) n) k.natAbs) le_rfl
  have hsnd : Measurable[⨆ n, filt (E := E) n] (fun x : (ℤ → E) × ℝ => x.2) :=
    (measurable_snd.comp (comap_measurable (proj (E := E) 0))).mono
      (le_iSup (fun n => filt (E := E) n) 0) le_rfl
  have hid : Measurable[⨆ n, filt (E := E) n] (fun x : (ℤ → E) × ℝ => x) := hfst.prodMk hsnd
  exact fun s hs => hid hs

/-- The filtration `(𝒢_n)`. -/
def backFiltration : Filtration ℕ (inferInstance : MeasurableSpace ((ℤ → E) × ℝ)) :=
  ⟨filt, fun _ _ h => filt_mono h, filt_le⟩

theorem backFiltration_apply (n : ℕ) : (backFiltration (E := E)) n = filt n := rfl

theorem filt_zero : filt (E := E) 0 = futureSigma E := by
  have : proj (E := E) 0 = fun x : (ℤ → E) × ℝ => ((fun n : ℕ => x.1 n), x.2) := by
    funext x
    refine Prod.ext (funext fun k => ?_) rfl
    simp [proj]
  rw [filt, this, futureSigma]

/-! ### The conditional probabilities `p_n` -/

variable (μ : Measure E) [IsProbabilityMeasure μ]

theorem measurable_condProb {A : Set ((ℤ → E) × ℝ)} (hA : MeasurableSet A) (n : ℕ) :
    Measurable (condProb μ A n) :=
  measurable_measure_prodMk_left ((measurable_respl n) hA)

theorem measurable_filt_condProb {A : Set ((ℤ → E) × ℝ)} (hA : MeasurableSet A) (n : ℕ) :
    Measurable[filt n] (condProb μ A n) := by
  set S : Set (((ℕ → E) × ℝ) × (ℤ → E)) := {q | (extend n q.2 q.1.1, q.1.2) ∈ A}
  have hS : MeasurableSet S :=
    (((measurable_extend n).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst)) hA
  have hq : Measurable fun y : (ℕ → E) × ℝ => (Measure.infinitePi fun _ : ℤ => μ) (Prod.mk y ⁻¹' S) :=
    measurable_measure_prodMk_left hS
  have heq : condProb μ A n =
      (fun y : (ℕ → E) × ℝ => (Measure.infinitePi fun _ : ℤ => μ) (Prod.mk y ⁻¹' S)) ∘ proj n := by
    funext x
    simp only [condProb, Function.comp, S]
    congr 1
    ext ω''
    simp only [mem_preimage, mem_ofPred_eq, respl_eq_extend]
  rw [heq]
  exact hq.comp (comap_measurable _)

theorem condProb_le_one (A : Set ((ℤ → E) × ℝ)) (n : ℕ) (x : (ℤ → E) × ℝ) : condProb μ A n x ≤ 1 :=
  prob_le_one

/-- The splice identity: for `s ∈ 𝒢_n`, `(P ⊗ γ)(A ∩ s) = ∫⁻_s p_n d(P ⊗ γ)`. -/
theorem measure_inter_eq_setLIntegral (γ : Measure ℝ) [SFinite γ] {A : Set ((ℤ → E) × ℝ)}
    (hA : MeasurableSet A) {n : ℕ} {s : Set ((ℤ → E) × ℝ)} (hs : MeasurableSet[filt n] s) :
    ((Measure.infinitePi fun _ : ℤ => μ).prod γ) (A ∩ s) =
      ∫⁻ x in s, condProb μ A n x ∂((Measure.infinitePi fun _ : ℤ => μ).prod γ) := by
  have hs' : MeasurableSet s := filt_le n s hs
  have hpre : respl n ⁻¹' (A ∩ s) = (s ×ˢ (univ : Set (ℤ → E))) ∩ respl n ⁻¹' A := by
    ext q
    obtain ⟨x, ω''⟩ := q
    simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true, mem_respl_iff hs x ω'']
    tauto
  have hT : MeasurableSet ((s ×ˢ (univ : Set (ℤ → E))) ∩ respl n ⁻¹' A) :=
    (hs'.prod MeasurableSet.univ).inter ((measurable_respl n) hA)
  rw [← (measurePreserving_respl μ γ n).measure_preimage (hA.inter hs').nullMeasurableSet, hpre,
    Measure.prod_apply hT, ← lintegral_indicator hs']
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    simp only [condProb]
    congr 1
    ext ω''
    simp [hx]
  · rw [indicator_of_notMem hx]
    have : Prod.mk x ⁻¹' ((s ×ˢ (univ : Set (ℤ → E))) ∩ respl n ⁻¹' A) = ∅ := by
      ext ω''
      simp [hx]
    rw [this, measure_empty]

/-- `E[1_A | 𝒢_n] = p_n` for the probability measure `P ⊗ γ`. -/
theorem condExp_indicator_ae_eq (γ : Measure ℝ) [IsProbabilityMeasure γ] {A : Set ((ℤ → E) × ℝ)}
    (hA : MeasurableSet A) (n : ℕ) :
    (fun x => (condProb μ A n x).toReal) =ᵐ[(Measure.infinitePi fun _ : ℤ => μ).prod γ]
      ((Measure.infinitePi fun _ : ℤ => μ).prod γ)[A.indicator (fun _ => (1 : ℝ)) | filt n] := by
  set ν' := (Measure.infinitePi fun _ : ℤ => μ).prod γ
  have hm : Measurable (fun x => (condProb μ A n x).toReal) := (measurable_condProb μ hA n).ennreal_toReal
  have hint : Integrable (fun x => (condProb μ A n x).toReal) ν' := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using condProb_le_one μ A n x)
  refine ae_eq_condExp_of_forall_setIntegral_eq (filt_le n) ((integrable_const 1).indicator hA)
    (fun s _ _ => hint.integrableOn) (fun s hs _ => ?_) ?_
  · rw [integral_toReal (measurable_condProb μ hA n).aemeasurable
      (ae_of_all _ fun x => (condProb_le_one μ A n x).trans_lt ENNReal.one_lt_top),
      ← measure_inter_eq_setLIntegral μ γ hA hs, integral_indicator_const (1 : ℝ) hA,
      smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply hA]
  · exact ((measurable_filt_condProb μ hA n).ennreal_toReal.stronglyMeasurable).aestronglyMeasurable

/-! ### Invariance: `p_n = p_0 ∘ T^{−n}` -/

/-- The inverse shift by `n` preserves `μ^{⊗ℤ}`. -/
theorem measurePreserving_shiftSub (n : ℕ) :
    MeasurePreserving (fun (ω : ℤ → E) (m : ℤ) => ω (m - n)) (Measure.infinitePi fun _ : ℤ => μ)
      (Measure.infinitePi fun _ : ℤ => μ) := by
  refine ⟨measurable_pi_iff.2 fun m => measurable_pi_apply (m - n), ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℤ => E) (fun _ : ℤ => μ) (Equiv.addRight (n : ℤ))
  have hfun : (MeasurableEquiv.piCongrLeft (fun _ : ℤ => E) (Equiv.addRight (n : ℤ)) : (ℤ → E) → ℤ → E) =
      fun ω m => ω (m - n) := by
    funext ω m
    rw [MeasurableEquiv.coe_piCongrLeft]
    have := Equiv.piCongrLeft_apply_apply (fun _ : ℤ => E) (Equiv.addRight (n : ℤ)) ω (m - n)
    simpa using this
  rw [hfun] at h
  exact h

omit [MeasurableSpace E] in
theorem iterate_skewTinv_respl (Z : E → ℝ) (n : ℕ) (x : (ℤ → E) × ℝ) (ω'' : ℤ → E) :
    (skewTinv Z)^[n] (respl n (x, ω'')) = respl 0 ((skewTinv Z)^[n] x, fun m => ω'' (m - n)) := by
  rw [iterate_skewTinv, iterate_skewTinv]
  refine Prod.ext (funext fun m => ?_) ?_
  · simp only [respl, splice, Nat.cast_zero, neg_zero]
    by_cases hm : (0 : ℤ) ≤ m
    · rw [ite_eq_left (by omega), ite_eq_left hm]
    · rw [ite_eq_right (by omega), ite_eq_right hm]
  · simp only [respl]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    simp only [splice]
    rw [ite_eq_left (by omega)]

theorem condProb_eq_comp_iterate {Z : E → ℝ} {A : Set ((ℤ → E) × ℝ)}
    (hA : MeasurableSet A) (hinv : skewTinv Z ⁻¹' A = A) (n : ℕ) (x : (ℤ → E) × ℝ) :
    condProb μ A n x = condProb μ A 0 ((skewTinv Z)^[n] x) := by
  have hinvn : ∀ y, (skewTinv Z)^[n] y ∈ A ↔ y ∈ A := by
    intro y
    induction n generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, ih]
      exact Set.ext_iff.1 hinv y
  have hset : Prod.mk x ⁻¹' (respl n ⁻¹' A) =
      (fun (ω : ℤ → E) (m : ℤ) => ω (m - n)) ⁻¹'
        (Prod.mk ((skewTinv Z)^[n] x) ⁻¹' (respl 0 ⁻¹' A)) := by
    ext ω''
    simp only [mem_preimage]
    rw [← hinvn, iterate_skewTinv_respl]
  have hmeas : MeasurableSet (Prod.mk ((skewTinv Z)^[n] x) ⁻¹' (respl (E := E) 0 ⁻¹' A)) :=
    measurable_prodMk_left ((measurable_respl 0) hA)
  rw [condProb, hset, (measurePreserving_shiftSub μ n).measure_preimage hmeas.nullMeasurableSet, condProb]

/-! ### The backward step -/

theorem ae_tendsto_condProb {Z : E → ℝ} (γ : Measure ℝ) [IsProbabilityMeasure γ]
    {A : Set ((ℤ → E) × ℝ)} (hA : MeasurableSet A) (hinv : skewTinv Z ⁻¹' A = A) :
    ∀ᵐ x ∂((Measure.infinitePi fun _ : ℤ => μ).prod γ),
      Tendsto (fun n => (condProb μ A 0 ((skewTinv Z)^[n] x)).toReal) atTop
        (𝓝 (A.indicator (fun _ => (1 : ℝ)) x)) := by
  set ν' := (Measure.infinitePi fun _ : ℤ => μ).prod γ
  have hsup : (⨆ n, (backFiltration (E := E)) n) = ⨆ n, filt (E := E) n := rfl
  have hAsup : MeasurableSet[⨆ n, (backFiltration (E := E)) n] A := by
    rw [hsup]
    exact le_iSup_filt A hA
  have hlevy := ((integrable_const (1 : ℝ)).indicator hA (μ := ν')).tendsto_ae_condExp
    (ℱ := backFiltration (E := E)) ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hAsup)
  have hce : ∀ᵐ x ∂ν', ∀ n, (condProb μ A n x).toReal =
      (ν'[A.indicator (fun _ => (1 : ℝ)) | filt n]) x :=
    ae_all_iff.2 fun n => condExp_indicator_ae_eq μ γ hA n
  filter_upwards [hlevy, hce] with x hx hx'
  have : (fun n => (condProb μ A 0 ((skewTinv Z)^[n] x)).toReal) =
      fun n => (ν'[A.indicator (fun _ => (1 : ℝ)) | (backFiltration (E := E)) n]) x := by
    funext n
    rw [← condProb_eq_comp_iterate μ hA hinv n x, backFiltration_apply]
    exact hx' n
  rw [this]
  exact hx

theorem scaleNu_ac (γ : Measure ℝ) [SFinite γ] (hγ : volume ≪ γ) :
    scaleNu μ ≪ (Measure.infinitePi fun _ : ℤ => μ).prod γ :=
  Measure.AbsolutelyContinuous.rfl.prod hγ

theorem ac_scaleNu (γ : Measure ℝ) [SFinite γ] (hγ : γ ≪ volume) :
    (Measure.infinitePi fun _ : ℤ => μ).prod γ ≪ scaleNu μ :=
  Measure.AbsolutelyContinuous.rfl.prod hγ

/-- With backward conservativity, `p_0 ∈ {0, 1}` `ν`-a.e. -/
theorem ae_condProb_zero_or_one {Z : E → ℝ} (hcons : Conservative (skewTinv Z) (scaleNu μ))
    {A : Set ((ℤ → E) × ℝ)} (hA : MeasurableSet A) (hinv : skewTinv Z ⁻¹' A = A) :
    ∀ᵐ x ∂(scaleNu μ), condProb μ A 0 x = 0 ∨ condProb μ A 0 x = 1 := by
  set f : (ℤ → E) × ℝ → ℝ := fun x => (condProb μ A 0 x).toReal
  have hf : Measurable f := (measurable_condProb μ hA 0).ennreal_toReal
  have hlim : ∀ᵐ x ∂(scaleNu μ), Tendsto (fun n => f ((skewTinv Z)^[n] x)) atTop
      (𝓝 (A.indicator (fun _ => (1 : ℝ)) x)) :=
    scaleNu_ac μ (gaussianReal 0 1) (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
      (ae_tendsto_condProb μ (gaussianReal 0 1) hA hinv)
  -- the sets `{ε < f < 1 − ε}` are null
  have hband : ∀ m : ℕ, ∀ᵐ x ∂(scaleNu μ), f x ∉ Ioo (1 / ((m : ℝ) + 1)) (1 - 1 / ((m : ℝ) + 1)) := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := Nat.one_div_pos_of_nat
    filter_upwards [ae_frequently_mem_of_conservative hcons (hf measurableSet_Ioo), hlim] with x hrec hx hmem
    have hfreq := hrec hmem
    set a := A.indicator (fun _ => (1 : ℝ)) x
    have hev : ∀ᶠ n in atTop, f ((skewTinv Z)^[n] x) ∈ Ioo (a - ε) (a + ε) :=
      hx (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hev).exists
    simp only [mem_preimage, mem_Ioo] at hn1 hn2
    by_cases hxA : x ∈ A
    · have : a = 1 := indicator_of_mem hxA _
      rw [this] at hn2
      linarith [hn1.2, hn2.1]
    · have : a = 0 := indicator_of_notMem hxA _
      rw [this] at hn2
      linarith [hn1.1, hn2.2]
  filter_upwards [ae_all_iff.2 hband] with x hx
  have hle : condProb μ A 0 x ≤ 1 := condProb_le_one μ A 0 x
  have hne : condProb μ A 0 x ≠ ∞ := (hle.trans_lt ENNReal.one_lt_top).ne
  by_contra hcon
  obtain ⟨hc0, hc1⟩ := not_or.1 hcon
  have h0 : 0 < f x := ENNReal.toReal_pos hc0 hne
  have h1 : f x < 1 := by
    have : f x ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    refine lt_of_le_of_ne this fun h => ?_
    exact hc1 ((ENNReal.toReal_eq_one_iff _).1 h)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min h0 (sub_pos.2 h1))
  exact hx m ⟨(hm.trans_le (min_le_left _ _)), by linarith [min_le_right (f x) (1 - f x)]⟩

/-- ERG-BACK in general form: only the conservativity of `T⁻¹` is used (neither `Measurable Z` nor the law of
`Z`); the headline plugs in ERG-CONS (`skewT_preserving_conservative`, conjunct 4). -/
theorem exists_future_ae_eq_of_conservative {Z : E → ℝ}
    (hcons : Conservative (skewTinv Z) (scaleNu μ)) {A : Set ((ℤ → E) × ℝ)} (hA : MeasurableSet A)
    (hinv : skewT Z ⁻¹' A = A) :
    ∃ A', MeasurableSet[futureSigma E] A' ∧ A =ᵐ[scaleNu μ] A' := by
  have hinv' : skewTinv Z ⁻¹' A = A := by
    ext y
    rw [mem_preimage, ← Set.ext_iff.1 hinv (skewTinv Z y), mem_preimage, skewT_skewTinv]
  set p := condProb μ A 0
  set A' : Set ((ℤ → E) × ℝ) := p ⁻¹' {1}
  have hA'0 : MeasurableSet[filt 0] A' := measurable_filt_condProb μ hA 0 (measurableSet_singleton 1)
  have hA' : MeasurableSet A' := filt_le 0 A' hA'0
  refine ⟨A', filt_zero (E := E) ▸ hA'0, ?_⟩
  set ν' := (Measure.infinitePi fun _ : ℤ => μ).prod (gaussianReal 0 1)
  have hνν' : scaleNu μ ≪ ν' :=
    scaleNu_ac μ (gaussianReal 0 1) (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hν'ν : ν' ≪ scaleNu μ :=
    ac_scaleNu μ (gaussianReal 0 1) (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  have h01 : ∀ᵐ x ∂ν', p x = 0 ∨ p x = 1 := hν'ν (ae_condProb_zero_or_one μ hcons hA hinv')
  -- `ν'(A ∩ A') = ν'(A')`
  have hAA' : ν' (A ∩ A') = ν' A' := by
    rw [measure_inter_eq_setLIntegral μ (gaussianReal 0 1) hA hA'0]
    rw [setLIntegral_congr_fun hA' (fun x (hx : x ∈ A') => (hx : p x = 1)), setLIntegral_const, one_mul]
  -- `ν'(A) = ν'(A')`
  have hAeq : ν' A = ν' A' := by
    have h := measure_inter_eq_setLIntegral μ (gaussianReal 0 1) hA (s := univ) (n := 0) MeasurableSet.univ
    rw [inter_univ, Measure.restrict_univ] at h
    rw [h, ← lintegral_indicator_one hA']
    refine lintegral_congr_ae ?_
    filter_upwards [h01] with x hx
    rcases hx with hx | hx
    · have : x ∉ A' := by simp [A', hx]
      rw [indicator_of_notMem this]
      exact hx
    · have : x ∈ A' := hx
      rw [indicator_of_mem this]
      exact hx
  have hfin : ν' (A ∩ A') ≠ ∞ := measure_ne_top _ _
  have hd1 : ν' (A \ A') = 0 := by
    rw [← sdiff_self_inter, measure_sdiff inter_subset_left (hA.inter hA').nullMeasurableSet hfin,
      hAA', hAeq, tsub_self]
  have hd2 : ν' (A' \ A) = 0 := by
    rw [← sdiff_inter_self_eq_sdiff, measure_sdiff inter_subset_right (hA.inter hA').nullMeasurableSet hfin, hAA',
      tsub_self]
  exact ae_eq_set.2 ⟨hνν' hd1, hνν' hd2⟩

end Backward

/-- ERG-BACK (A19, `LM:lem3.1#appA-future`): invariant sets are future-measurable up to null sets. -/
theorem exists_future_ae_eq_of_invariant {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (Z : E → ℝ) (hZ : Measurable Z) (hZlaw : μ.map Z = gaussianReal 0 1) {A : Set ((ℤ → E) × ℝ)}
    (hA : MeasurableSet A) (hinv : skewT Z ⁻¹' A = A) :
    ∃ A', MeasurableSet[futureSigma E] A' ∧ A =ᵐ[scaleNu μ] A' :=
  Backward.exists_future_ae_eq_of_conservative μ (skewT_preserving_conservative μ Z hZ hZlaw).2.2.2.1 hA hinv

end LocalMeasureNonexistence.Ergodic
