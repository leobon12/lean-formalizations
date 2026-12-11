import PositiveQMetric.S18.AssemblyScenes
import PositiveQMetric.S21.B_10Selector
import PositiveQMetric.S16.B_Inputs
import PositiveQMetric.S17.PathTests
import PositiveQMetric.S18.CappedToBuffered

/-!
# Scene fields from landed contracts (Proposition 13.19, SV-21.7)

Two fields of `S18SurvivorScene` are supplied by landed theorems:

* `hroute_of_s16_insertion`: the insertion routes `hroute` are literally the
  first clause of the conclusion of Proposition 13.19 for the canonical metric
  (`s16_signed_local_contract_canonical`, S16/Unconditional; the LFPP version
  `s16_signed_local_contract_lfpp`, S11): for every perturbation `g` vanishing on
  the region `W`, any two contacts are joined inside `W` with
  `exp(-ξ(f+g))`-weighted length `< a/2`. Applied with the window visits of the
  menu path among the contacts.
* `hsel_of_s21_selector`: the weighted-geodesic selector `hsel` (one minimizer of
  every discounted problem `D_{h-f_Z}[K](P 0, P L)`, `Z` any label set) from
  SV-21.7's attainment (`s21B_exists_discount_selector`, S21/B_10Selector), given
  that each discounted competitor is a lower-semicontinuous metric equal to the
  Weyl-weighted `D` (Definition 1.1(iii) at the field `h - f_Z`) and is finite.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- The insertion routes of a survivor scene from Proposition 13.19's first
clause (S16's conclusion shape), when every window visit of the path is a contact
of the configuration. -/
theorem hroute_of_s16_insertion {X Contact : Type*} (D : ExtMetric X) (f : X → ℝ)
    (ξ a : ℝ) (W : Set X) (contact : Contact → X)
    (h16 : ∀ x y : Contact, ∀ g : X → ℝ, (∀ z ∈ W, g z = 0) →
      ∃ Q : Path (D.pt (contact x)) (D.pt (contact y)), (∀ t, D.val (Q t) ∈ W) ∧
        D.len (D.val ∘ Q.extend) 0 1 ≠ ∞ ∧
        D.weightedLen (fun z => Real.exp (-ξ * (f z + g z))) (D.val ∘ Q.extend) 0 1 <
          ENNReal.ofReal (a / 2))
    (P : ℝ → X) (V : Set ℝ) (hcov : ∀ τ ∈ V, ∃ x, contact x = P τ) :
    ∀ g : X → ℝ, (∀ z ∈ W, g z = 0) → ∀ τ ∈ V, ∀ τ' ∈ V,
      ∃ Q : Path (D.pt (P τ)) (D.pt (P τ')), (∀ t, D.val (Q t) ∈ W) ∧
        D.weightedLen (fun z => Real.exp (-ξ * (f z + g z))) (D.val ∘ Q.extend) 0 1 <
          ENNReal.ofReal (a / 2) := by
  intro g hg τ hτ τ' hτ'
  obtain ⟨x, hx⟩ := hcov τ hτ
  obtain ⟨y, hy⟩ := hcov τ' hτ'
  obtain ⟨Q, hQW, -, hQlen⟩ := h16 x y g hg
  rw [← hx, ← hy]
  exact ⟨Q, hQW, hQlen⟩

/-- The selector field of a survivor scene from SV-21.7's attainment: one
minimizer of every discounted problem between the menu points. -/
theorem hsel_of_s21_selector {X α : Type*} [MetricSpace X] (D : ExtMetric X) {K : Set X}
    (hK : IsCompact K) (f : α → X → ℝ) (ξ : ℝ) (P : ℝ → X) (L : ℝ) (hP0 : P 0 ∈ K)
    (hPL : P L ∈ K) (hw : ∀ J : Finset α, Continuous (discountWeight f ξ J ∘ D.val))
    (DJ : Finset α → LSCMetric X)
    (hDJ : ∀ J, (DJ J).toExtMetric =
      D.weighted (discountWeight f ξ J) (hw J) (fun _ => Real.exp_pos _))
    (hfin : ∀ J, D.weightedDistOn (discountWeight f ξ J) K (P 0, P L) < ⊤) :
    ∃ sel : Finset α → (ℝ → X) × ℝ × ℝ, ∀ Z, D.IsCurve (sel Z).1 (sel Z).2.1 (sel Z).2.2 ∧
      MapsTo (sel Z).1 (Icc (sel Z).2.1 (sel Z).2.2) K ∧
      (sel Z).1 (sel Z).2.1 = P 0 ∧ (sel Z).1 (sel Z).2.2 = P L ∧
      D.weightedLen (discountWeight f ξ Z) (sel Z).1 (sel Z).2.1 (sel Z).2.2 =
        D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) := by
  have hfin' : ∀ J, (⨅ x ∈ ({P 0} : Set X), ⨅ y ∈ ({P L} : Set X),
      D.weightedDistOn (discountWeight f ξ J) K (x, y)) < ⊤ := by
    intro J
    simp only [iInf_singleton]
    exact hfin J
  obtain ⟨sel, hsel⟩ := s21B_exists_discount_selector D (fun J => discountWeight f ξ J) hw
    (fun _ _ => Real.exp_pos _) DJ hDJ hK isClosed_singleton isClosed_singleton
    (singleton_subset_iff.mpr hP0) (singleton_subset_iff.mpr hPL) hfin'
  refine ⟨fun Z => (sel Z, 0, 1), fun Z => ?_⟩
  obtain ⟨hc, hmaps, h0, h1, hlen⟩ := hsel Z
  refine ⟨hc, hmaps, h0, h1, ?_⟩
  simp only [iInf_singleton] at hlen
  exact hlen

/-- `hsep` of a survivor scene from the profile supports of Proposition 13.19
(`tsupport f ⊆ V ∩ U` in S16's conclusion): a profile vanishes on every region
disjoint from its support region. -/
theorem hsep_of_tsupport {X α : Type*} [TopologicalSpace X] (f : α → X → ℝ)
    (Rg W : α → Set X) (hsupp : ∀ j, tsupport (f j) ⊆ Rg j) {i j : α}
    (hdisj : Disjoint (Rg j) (W i)) : ∀ z ∈ W i, f j z = 0 := by
  intro z hz
  by_contra hne
  have hzs : z ∈ tsupport (f j) := subset_tsupport _ (Function.mem_support.mpr hne)
  exact Set.disjoint_left.mp hdisj (hsupp j hzs) hz

/-- `hvanish` of a survivor scene from the profile support: if every path time
at which the path meets the support region lies in the interior of the window,
the profile vanishes at all other path times (outside the collectors all signed
profiles vanish, SV-18.17). -/
theorem hvanish_of_tsupport {X : Type*} [TopologicalSpace X] (f : X → ℝ) (Rg : Set X)
    (hsupp : tsupport f ⊆ Rg) (P : ℝ → X) (V : Set ℝ) {L : ℝ}
    (hwin : ∀ τ ∈ Icc 0 L, P τ ∈ Rg → τ ∈ interior V) :
    ∀ τ ∈ Icc 0 L, τ ∉ interior V → f (P τ) = 0 := by
  intro τ hτ hnot
  by_contra hne
  exact hnot (hwin τ hτ (hsupp (subset_tsupport _ (Function.mem_support.mpr hne))))

/-- The `hshort` field of a ledger scene on one window, from Proposition 13.19's
**active witness** (S16's `S16BActiveWitness`, the first alternative of its
active-or-inactive clause): on the common unit-speed `D`-path with weight `≤ 1`,
the active interval `[s,t]` has an `E`-shortcut inside `U ⊆ K` of weighted cost
`< c₁ · (t - s)`. -/
theorem hshort_of_activeWitness {X : Type*} (D E : ExtMetric X) {K U : Set X} (hUK : U ⊆ K)
    (w : X → ℝ) (P : ℝ → X) {a b threshold c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc a b)) (hw1 : ∀ τ ∈ Icc a b, w (P τ) ≤ 1)
    (hact : S16BActiveWitness D E w U threshold c₁ P a b) :
    ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧
      E.weightedDistOn w K (P s, P t) ≤ ENNReal.ofReal (c₁ * (t - s)) := by
  obtain ⟨s, t, has, hst, htb, -, -, Q, q₀, q₁, hQ, -, hQU, hQ0, hQ1, hlt⟩ := hact
  refine ⟨s, t, has, hst, htb, ?_⟩
  have hDlen : D.weightedLen w P s t ≤ ENNReal.ofReal (t - s) := by
    calc D.weightedLen w P s t ≤ ENNReal.ofReal 1 * curveLength (D.pt ∘ P) s t :=
          HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
            (fun τ hτ => hw1 τ ⟨has.trans hτ.1, hτ.2.trans htb⟩)
      _ = ENNReal.ofReal (t - s) := by
          rw [ENNReal.ofReal_one, one_mul, curveLength_of_hasUnitSpeedOn_Icc hunit
            ⟨has, hst.le.trans htb⟩ ⟨has.trans hst.le, htb⟩ hst.le]
  rw [← hQ0, ← hQ1]
  calc E.weightedDistOn w K (Q q₀, Q q₁) ≤ E.weightedLen w Q q₀ q₁ :=
        E.weightedDistOn_le_weightedLen w K hQ (hQU.mono_right hUK)
    _ ≤ ENNReal.ofReal c₁ * D.weightedLen w P s t := hlt.le
    _ ≤ ENNReal.ofReal c₁ * ENNReal.ofReal (t - s) := mul_le_mul' le_rfl hDlen
    _ = ENNReal.ofReal (c₁ * (t - s)) := (ENNReal.ofReal_mul hc₁).symm

/-- The insertion routes of a survivor scene from S17's **strict** insertion
obligation (`localInsertionObligation`: weighted internal `D`-cost `< a/2` in the
region `W`, with the label's own weight): an actual route inside `W` of weighted
length `< a/2`, which keeps its cost under every perturbation vanishing on `W`. -/
theorem hroute_of_weightedDistOn_lt {X : Type*} (D : ExtMetric X) (f : X → ℝ) (ξ a : ℝ)
    (W : Set X) (x y : X)
    (h : D.weightedDistOn (fun z => Real.exp (-ξ * f z)) W (x, y) < ENNReal.ofReal (a / 2)) :
    ∀ g : X → ℝ, (∀ z ∈ W, g z = 0) →
      ∃ Q : Path (D.pt x) (D.pt y), (∀ t, D.val (Q t) ∈ W) ∧
        D.weightedLen (fun z => Real.exp (-ξ * (f z + g z))) (D.val ∘ Q.extend) 0 1 <
          ENNReal.ofReal (a / 2) := by
  intro g hg
  simp only [ExtMetric.weightedDistOn, HigherDimLQGMetric.weylDistOn, iInf_lt_iff] at h
  obtain ⟨P, hc, h0, h1, hS, hlt⟩ := h
  let Q : Path (D.pt x) (D.pt y) :=
    { toFun := fun t => P t
      continuous_toFun := hc.comp_continuous continuous_subtype_val fun t => t.2
      source' := h0
      target' := h1 }
  have hmemW : ∀ s ∈ Icc (0 : ℝ) 1, D.val (P s) ∈ W := by
    intro s hs
    obtain ⟨z, hz, hzP⟩ := hS hs
    rw [← hzP]
    exact hz
  refine ⟨Q, fun t => hmemW t t.2, ?_⟩
  have hext : EqOn (D.pt ∘ (D.val ∘ Q.extend)) P (Icc 0 1) := by
    intro t ht
    show Q.extend t = P t
    rw [show t = ((⟨t, ht⟩ : Icc (0 : ℝ) 1) : ℝ) from rfl, Path.extend_extends' Q ⟨t, ht⟩]
    rfl
  calc D.weightedLen (fun z => Real.exp (-ξ * (f z + g z))) (D.val ∘ Q.extend) 0 1
      = HigherDimLQGMetric.weightedLength ((fun z => Real.exp (-ξ * (f z + g z))) ∘ D.val)
          (D.pt ∘ (D.val ∘ Q.extend)) 0 1 := rfl
    _ = HigherDimLQGMetric.weightedLength ((fun z => Real.exp (-ξ * (f z + g z))) ∘ D.val)
          P 0 1 := HigherDimLQGMetric.weightedLength_congr hext
    _ = HigherDimLQGMetric.weightedLength ((fun z => Real.exp (-ξ * f z)) ∘ D.val) P 0 1 := by
          apply HigherDimLQGMetric.weightedLength_congr_weight
          intro s hs
          simp only [Function.comp_apply, hg _ (hmemW s hs), add_zero]
    _ < ENNReal.ofReal (a / 2) := hlt

/-- The `hshort` / `hshortlen` fields of a ledger scene on one label, from S17's
**activity** clause (`ActiveInterval`, the first alternative of the working event's
path obligation) for the label's code, i.e. the common unit-speed path `P`
reparametrized on the label's visit `[u, v]`: an active interval `[ia, ib]` of
`D`-weighted length `> b` with an `E`-shortcut in `U ⊆ K` of ratio `< c₁`; with
activity weight `w ≤ 1` along `P` and target weight `wZ ≤ w` on `U`, the target cost of
`[ia, ib]` is `≤ c₁ (ib - ia)` and `ib - ia > b`. -/
theorem hshort_of_activeInterval {X : Type*} (D E : ExtMetric X) {K U : Set X}
    (hUK : U ⊆ K) (w wZ : X → ℝ) (hwZ : ∀ x ∈ U, wZ x ≤ w x) (P : ℝ → X) {u v b c1 : ℝ}
    (huv : u < v) (hc1 : 0 ≤ c1) (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc u v))
    (hw1 : ∀ τ ∈ Icc u v, w (P τ) ≤ 1) (code : ℝ → X)
    (hcode : ∀ σ ∈ Icc (0 : ℝ) 1, code σ = P (u + σ * (v - u)))
    (hact : S17.ActiveInterval D E w U b c1 code) :
    ∃ ia ib, u ≤ ia ∧ ia < ib ∧ ib ≤ v ∧ b < ib - ia ∧
      E.weightedDistOn wZ K (P ia, P ib) ≤ ENNReal.ofReal (c1 * (ib - ia)) := by
  obtain ⟨s, t, hs0, hst, ht1, hmaps, hlow, hshort⟩ := hact
  set φ : ℝ → ℝ := fun σ => u + σ * (v - u) with hφ
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hφmono : MonotoneOn φ (Icc s t) := fun x _ y _ hxy => by
    simp only [hφ]; nlinarith
  have hφs : u ≤ φ s := by simp only [hφ]; nlinarith
  have hφst : φ s < φ t := by simp only [hφ]; nlinarith
  have hφt : φ t ≤ v := by simp only [hφ]; nlinarith
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hst.le.trans ht1⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hst.le, ht1⟩
  -- the active length is the weighted length of `P` on `[φ s, φ t]`
  have hlen : D.weightedLen w code s t = D.weightedLen w P (φ s) (φ t) := by
    have hcongr : EqOn (D.pt ∘ code) ((D.pt ∘ P) ∘ φ) (Icc s t) := by
      intro σ hσ
      simp only [Function.comp_apply]
      rw [hcode σ ⟨hs0.trans hσ.1, hσ.2.trans ht1⟩]
    calc D.weightedLen w code s t
        = HigherDimLQGMetric.weightedLength (w ∘ D.val) (D.pt ∘ code) s t := rfl
      _ = HigherDimLQGMetric.weightedLength (w ∘ D.val) ((D.pt ∘ P) ∘ φ) s t :=
          HigherDimLQGMetric.weightedLength_congr hcongr
      _ = HigherDimLQGMetric.weightedLength (w ∘ D.val) (D.pt ∘ P) (φ s) (φ t) :=
          HigherDimLQGMetric.weightedLength_comp_monotoneOn hst.le (by fun_prop) hφmono
  have hDlen : D.weightedLen w P (φ s) (φ t) ≤ ENNReal.ofReal (φ t - φ s) := by
    calc D.weightedLen w P (φ s) (φ t) ≤ ENNReal.ofReal 1 * curveLength (D.pt ∘ P) (φ s) (φ t) :=
          HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
            (fun τ hτ => hw1 τ ⟨hφs.trans hτ.1, hτ.2.trans hφt⟩)
      _ = ENNReal.ofReal (φ t - φ s) := by
          rw [ENNReal.ofReal_one, one_mul, curveLength_of_hasUnitSpeedOn_Icc hunit
            ⟨hφs, hφst.le.trans hφt⟩ ⟨hφs.trans hφst.le, hφt⟩ hφst.le]
  refine ⟨φ s, φ t, hφs, hφst, hφt, ?_, ?_⟩
  · have h := hlow.trans_le (hlen ▸ hDlen)
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp h).1
  · have hcs : code s = P (φ s) := hcode s hsI
    have hct : code t = P (φ t) := hcode t htI
    calc E.weightedDistOn wZ K (P (φ s), P (φ t))
        ≤ E.weightedDistOn wZ U (P (φ s), P (φ t)) := E.weightedDistOn_anti _ hUK _
      _ ≤ E.weightedDistOn w U (P (φ s), P (φ t)) := E.weightedDistOn_mono_weight U hwZ _
      _ = E.weightedDistOn w U (code s, code t) := by rw [hcs, hct]
      _ ≤ ENNReal.ofReal c1 * D.weightedLen w code s t := hshort.le
      _ ≤ ENNReal.ofReal c1 * ENNReal.ofReal (φ t - φ s) := by
          rw [hlen]; exact mul_le_mul' le_rfl hDlen
      _ = ENNReal.ofReal (c1 * (φ t - φ s)) := (ENNReal.ofReal_mul hc1).symm

/-- `hshort_of_activeInterval` with the active interval chosen before the target
weight: one interval serves every target weight `≤ w` on `U`. -/
theorem activeInterval_shortcut {X : Type*} (D E : ExtMetric X) {K U : Set X}
    (hUK : U ⊆ K) (w : X → ℝ) (P : ℝ → X) {u v b c1 : ℝ}
    (huv : u < v) (hc1 : 0 ≤ c1) (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc u v))
    (hw1 : ∀ τ ∈ Icc u v, w (P τ) ≤ 1) (code : ℝ → X)
    (hcode : ∀ σ ∈ Icc (0 : ℝ) 1, code σ = P (u + σ * (v - u)))
    (hact : S17.ActiveInterval D E w U b c1 code) :
    ∃ ia ib, u ≤ ia ∧ ia < ib ∧ ib ≤ v ∧ b < ib - ia ∧
      ∀ wZ : X → ℝ, (∀ x ∈ U, wZ x ≤ w x) →
        E.weightedDistOn wZ K (P ia, P ib) ≤ ENNReal.ofReal (c1 * (ib - ia)) := by
  obtain ⟨s, t, hs0, hst, ht1, hmaps, hlow, hshort⟩ := hact
  set φ : ℝ → ℝ := fun σ => u + σ * (v - u) with hφ
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hφmono : MonotoneOn φ (Icc s t) := fun x _ y _ hxy => by
    simp only [hφ]; nlinarith
  have hφs : u ≤ φ s := by simp only [hφ]; nlinarith
  have hφst : φ s < φ t := by simp only [hφ]; nlinarith
  have hφt : φ t ≤ v := by simp only [hφ]; nlinarith
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hst.le.trans ht1⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hst.le, ht1⟩
  -- the active length is the weighted length of `P` on `[φ s, φ t]`
  have hlen : D.weightedLen w code s t = D.weightedLen w P (φ s) (φ t) := by
    have hcongr : EqOn (D.pt ∘ code) ((D.pt ∘ P) ∘ φ) (Icc s t) := by
      intro σ hσ
      simp only [Function.comp_apply]
      rw [hcode σ ⟨hs0.trans hσ.1, hσ.2.trans ht1⟩]
    calc D.weightedLen w code s t
        = HigherDimLQGMetric.weightedLength (w ∘ D.val) (D.pt ∘ code) s t := rfl
      _ = HigherDimLQGMetric.weightedLength (w ∘ D.val) ((D.pt ∘ P) ∘ φ) s t :=
          HigherDimLQGMetric.weightedLength_congr hcongr
      _ = HigherDimLQGMetric.weightedLength (w ∘ D.val) (D.pt ∘ P) (φ s) (φ t) :=
          HigherDimLQGMetric.weightedLength_comp_monotoneOn hst.le (by fun_prop) hφmono
  have hDlen : D.weightedLen w P (φ s) (φ t) ≤ ENNReal.ofReal (φ t - φ s) := by
    calc D.weightedLen w P (φ s) (φ t) ≤ ENNReal.ofReal 1 * curveLength (D.pt ∘ P) (φ s) (φ t) :=
          HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
            (fun τ hτ => hw1 τ ⟨hφs.trans hτ.1, hτ.2.trans hφt⟩)
      _ = ENNReal.ofReal (φ t - φ s) := by
          rw [ENNReal.ofReal_one, one_mul, curveLength_of_hasUnitSpeedOn_Icc hunit
            ⟨hφs, hφst.le.trans hφt⟩ ⟨hφs.trans hφst.le, hφt⟩ hφst.le]
  refine ⟨φ s, φ t, hφs, hφst, hφt, ?_, ?_⟩
  · have h := hlow.trans_le (hlen ▸ hDlen)
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp h).1
  · intro wZ hwZ
    have hcs : code s = P (φ s) := hcode s hsI
    have hct : code t = P (φ t) := hcode t htI
    calc E.weightedDistOn wZ K (P (φ s), P (φ t))
        ≤ E.weightedDistOn wZ U (P (φ s), P (φ t)) := E.weightedDistOn_anti _ hUK _
      _ ≤ E.weightedDistOn w U (P (φ s), P (φ t)) := E.weightedDistOn_mono_weight U hwZ _
      _ = E.weightedDistOn w U (code s, code t) := by rw [hcs, hct]
      _ ≤ ENNReal.ofReal c1 * D.weightedLen w code s t := hshort.le
      _ ≤ ENNReal.ofReal c1 * ENNReal.ofReal (φ t - φ s) := by
          rw [hlen]; exact mul_le_mul' le_rfl hDlen
      _ = ENNReal.ofReal (c1 * (φ t - φ s)) := (ENNReal.ofReal_mul hc1).symm


/-- **The shortcut fields of a ledger scene for all active labels** from S17's
activity on each label's visit of the common path (visits pairwise disjoint): shortcut
intervals inside the visits (hence disjoint), longer than the activity threshold, each
an `E`-shortcut of ratio `< c₁` for every target weight below the activity weight. -/
theorem ledgerShortcuts_of_activeIntervals {X α : Type*} (D E : ExtMetric X) {K : Set X}
    (Act : Finset α) (U : α → Set X) (hUK : ∀ j ∈ Act, U j ⊆ K) (w : α → X → ℝ)
    (P : ℝ → X) (u v : α → ℝ) (huv : ∀ j ∈ Act, u j < v j)
    (hdisjV : ∀ j ∈ Act, ∀ j' ∈ Act, j ≠ j' → Disjoint (Icc (u j) (v j)) (Icc (u j') (v j')))
    {c1 : ℝ} (hc1 : 0 ≤ c1) (thr : α → ℝ)
    (hunit : ∀ j ∈ Act, HasUnitSpeedOn (D.pt ∘ P) (Icc (u j) (v j)))
    (hw1 : ∀ j ∈ Act, ∀ τ ∈ Icc (u j) (v j), w j (P τ) ≤ 1) (code : α → ℝ → X)
    (hcode : ∀ j ∈ Act, ∀ σ ∈ Icc (0 : ℝ) 1, code j σ = P (u j + σ * (v j - u j)))
    (hact : ∀ j ∈ Act, S17.ActiveInterval D E (w j) (U j) (thr j) c1 (code j)) :
    ∃ sa sb : α → ℝ, (∀ j ∈ Act, u j ≤ sa j ∧ sa j < sb j ∧ sb j ≤ v j ∧ thr j < sb j - sa j) ∧
      (∀ j ∈ Act, ∀ j' ∈ Act, j ≠ j' → Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j'))) ∧
      ∀ j ∈ Act, ∀ wZ : X → ℝ, (∀ x ∈ U j, wZ x ≤ w j x) →
        E.weightedDistOn wZ K (P (sa j), P (sb j)) ≤ ENNReal.ofReal (c1 * (sb j - sa j)) := by
  have h : ∀ j ∈ Act, ∃ ia ib, u j ≤ ia ∧ ia < ib ∧ ib ≤ v j ∧ thr j < ib - ia ∧
      ∀ wZ : X → ℝ, (∀ x ∈ U j, wZ x ≤ w j x) →
        E.weightedDistOn wZ K (P ia, P ib) ≤ ENNReal.ofReal (c1 * (ib - ia)) :=
    fun j hj => activeInterval_shortcut D E (hUK j hj) (w j) P (huv j hj) hc1 (hunit j hj)
      (hw1 j hj) (code j) (hcode j hj) (hact j hj)
  choose! sa sb hu hst hv hthr hcost using h
  refine ⟨sa, sb, fun j hj => ⟨hu j hj, hst j hj, hv j hj, hthr j hj⟩, ?_, hcost⟩
  intro j hj j' hj' hjj'
  exact (hdisjV j hj j' hj' hjj').mono (Icc_subset_Icc (hu j hj) (hv j hj))
    (Icc_subset_Icc (hu j' hj') (hv j' hj'))

end PositiveQMetric

#print axioms PositiveQMetric.hroute_of_s16_insertion
#print axioms PositiveQMetric.hsel_of_s21_selector
#print axioms PositiveQMetric.hsep_of_tsupport
#print axioms PositiveQMetric.hvanish_of_tsupport
#print axioms PositiveQMetric.hshort_of_activeWitness
#print axioms PositiveQMetric.hroute_of_weightedDistOn_lt
#print axioms PositiveQMetric.hshort_of_activeInterval
#print axioms PositiveQMetric.activeInterval_shortcut
#print axioms PositiveQMetric.ledgerShortcuts_of_activeIntervals
