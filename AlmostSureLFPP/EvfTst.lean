import AlmostSureLFPP.EvfMeas

/-!
# Measurability of tests, part 2: every test is a measurable condition on a pair of locally regular metrics

`ng_on`: for every test `t` and depth `v`, `Ng (t.On v)`: the failure of `t.On v D T` is the projection of a Borel set of pairs `(D,T)` of lsc metrics, as long as both are locally regular. `on_uMeas`: so there is a universally measurable set `R` of pairs with `(M,N) ∈ R ↔ t.On v M N`.

The test `junc` says "for every point of the shell there are rational centres and radii …": there are countably many choices, and for each of them the failure is a projection.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal unitInterval

namespace AlmostSureLFPP.Evf
open Skel
variable {d : ℕ}

theorem isCompact_lsph (z : Space d) (r : ℝ) : IsCompact (lsph z r) := (isCompact_cbox _ _).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)

/-! ### Distances of fixed compact sets -/

theorem measurable_set {U : Set (Space d)} {F : ℕ → Set (Space d)} (hU : Exh U F) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) :
    ∃ Φ : LSCMetric (Space d) → ℝ≥0∞, Measurable Φ ∧ ∀ M : LSCMetric (Space d), IsLocallyRegular M.toExtMetric → Φ M = intSetDist M.toExtMetric U A B := by
  have := isCompact_iff_compactSpace.1 hA
  have := isCompact_iff_compactSpace.1 hB
  refine ⟨_, measurable_gap (Z := LSCMetric (Space d)) (A := A) (B := B) continuous_id (a := fun p => p.2.1) (by fun_prop) (b := fun p => p.2.1) (by fun_prop) hU.cpt, fun M hM => ?_⟩
  have h := hU.gap_eq hM (Subtype.val : A → Space d) (Subtype.val : B → Space d)
  rw [Subtype.range_val, Subtype.range_val] at h
  exact h

theorem ng_le {U : Set (Space d)} {F : ℕ → Set (Space d)} (hU : Exh U F) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (c : ℝ≥0∞) : Ng fun E _ => intSetDist E U A B ≤ c := by
  obtain ⟨Φ, h1, h2⟩ := measurable_set hU hA hB
  exact ⟨{p | c < Φ p.1}, .of_meas (measurableSet_lt measurable_const (h1.comp measurable_fst)), fun M N hM _ => by rw [mem_ofPred_eq, h2 M hM, not_le]⟩

theorem ng_ge {U : Set (Space d)} {F : ℕ → Set (Space d)} (hU : Exh U F) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (c : ℝ≥0∞) : Ng fun E _ => c ≤ intSetDist E U A B := by
  obtain ⟨Φ, h1, h2⟩ := measurable_set hU hA hB
  exact ⟨{p | Φ p.1 < c}, .of_meas (measurableSet_lt (h1.comp measurable_fst) measurable_const), fun M N hM _ => by rw [mem_ofPred_eq, h2 M hM, not_le]⟩

/-! ### Joining -/

/-- a curve and its speed -/
abbrev Par (d : ℕ) : Type := C(I, Space d) × ℝ

theorem std_par : StandardBorelSpace (Par d) := by
  have : PolishSpace C(I, Space d) := inferInstance
  have : StandardBorelSpace C(I, Space d) := inferInstance
  exact inferInstance

/-- `exists_CS` with a name for the length -/
theorem exists_par {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {S A B : Set (Space d)} {P : ℝ → Space d} {a b : ℝ} (h : Cro D S A B P a b) :
    ∃ (f : C(I, Space d)) (K : ℝ), ENNReal.ofReal K = D.len P a b ∧ CS D S A B f K ∧ range f ⊆ tr P a b ∧ f 0 = P a ∧ f 1 = P b := by
  obtain ⟨f, hf⟩ := exists_CS hD h
  exact ⟨f, _, ENNReal.ofReal_toReal h.1.finite, hf⟩

section Gap
variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] {F : ℕ → Set (Space d)}

theorem gap_curves (hF : ∀ n, IsCompact (F n)) {N : Z → LSCMetric (Space d)} (hN : Continuous N) {f g : Z → C(I, Space d)} (hf : Continuous f) (hg : Continuous g) (ρ : ℝ) :
    Measurable fun z => ⨅ n, ⨅ s : I, ⨅ t : I × cbox (0 : Space d) ρ, intDist (N z).toExtMetric (F n) (g z s) (f z t.1 + t.2.1) := by
  have := isCompact_iff_compactSpace.1 (isCompact_cbox (0 : Space d) ρ)
  have ha : Continuous fun p : Z × I => g p.1 p.2 := by fun_prop
  have hb : Continuous fun p : Z × (I × cbox (0 : Space d) ρ) => f p.1 p.2.1 + p.2.2.1 := by fun_prop
  exact measurable_gap hN ha hb hF

theorem gap_set (hF : ∀ n, IsCompact (F n)) {N : Z → LSCMetric (Space d)} (hN : Continuous N) {f : Z → C(I, Space d)} (hf : Continuous f) {K : Set (Space d)} (hK : IsCompact K) (ρ : ℝ) :
    Measurable fun z => ⨅ n, ⨅ s : K, ⨅ t : I × cbox (0 : Space d) ρ, intDist (N z).toExtMetric (F n) s (f z t.1 + t.2.1) := by
  have := isCompact_iff_compactSpace.1 (isCompact_cbox (0 : Space d) ρ)
  have := isCompact_iff_compactSpace.1 hK
  have ha : Continuous fun p : Z × K => (p.2 : Space d) := by fun_prop
  have hb : Continuous fun p : Z × (I × cbox (0 : Space d) ρ) => f p.1 p.2.1 + p.2.2.1 := by fun_prop
  exact measurable_gap hN ha hb hF

theorem gap_ends {K : Set (Space d)} (hK : IsCompact K) {N : Z → LSCMetric (Space d)} (hN : Continuous N) {f : Z → C(I, Space d)} (hf : Continuous f) (ρ : ℝ) :
    Measurable fun z => ⨅ _ : ℕ, ⨅ s : cbox (0 : Space d) ρ, ⨅ t : cbox (0 : Space d) ρ, intDist (N z).toExtMetric K (f z 0 + s.1) (f z 1 + t.1) := by
  have := isCompact_iff_compactSpace.1 (isCompact_cbox (0 : Space d) ρ)
  have h0 : ∀ u : I, Continuous fun z => f z u := fun u => (continuous_eval_const u).comp hf
  have ha : Continuous fun p : Z × cbox (0 : Space d) ρ => f p.1 0 + p.2.1 := ((h0 0).comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
  have hb : Continuous fun p : Z × cbox (0 : Space d) ρ => f p.1 1 + p.2.1 := ((h0 1).comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
  exact measurable_gap hN ha hb (F := fun _ => K) fun _ => hK

theorem closed_curve {M : Z → LSCMetric (Space d)} (hM : Continuous M) {q : Z → Par d} (hq : Continuous q) {S A B : Set (Space d)} (hS : IsClosed S) (hA : IsClosed A) (hB : IsClosed B) : MeasurableSet {z | CS (M z).toExtMetric S A B (q z).1 (q z).2} :=
  ((isClosed_CS hS hA hB).preimage (hM.prodMk hq)).measurableSet

end Gap

/-- pairs of metrics -/
abbrev Prs (d : ℕ) : Type := LSCMetric (Space d) × LSCMetric (Space d)

theorem intSetDist_mono {E : ExtMetric (Space d)} {U A A' B B' : Set (Space d)} (hA : A ⊆ A') (hB : B ⊆ B') : intSetDist E U A' B' ≤ intSetDist E U A B :=
  (intSetDist_mono_left _ _ _ hA).trans (intSetDist_mono_right _ _ _ hB)

theorem ng_join {S₁ A₁ B₁ S₂ A₂ B₂ : Set (Space d)} (h₁ : IsClosed S₁) (h₁' : IsClosed A₁) (h₁'' : IsClosed B₁) (h₂ : IsClosed S₂) (h₂' : IsClosed A₂) (h₂'' : IsClosed B₂) {U : Set (Space d)} (hU : IsOpen U) (ρ α β γ : ℝ) :
    Ng fun E G => ∀ (P : ℝ → Space d) (a b : ℝ) (A : ℝ → Space d) (a' b' : ℝ), Cro E S₁ A₁ B₁ P a b → Cro G S₂ A₂ B₂ A a' b' →
      intSetDist G U (tr A a' b') (nb ρ (tr P a b)) ≤ ENNReal.ofReal α + ENNReal.ofReal β * G.len A a' b' + ENNReal.ofReal γ * E.len P a b := by
  obtain ⟨F, hF⟩ := exists_exh hU
  have := secondCountable_metrics (d := d)
  have := std_par (d := d)
  have := isCompact_iff_compactSpace.1 (isCompact_cbox (0 : Space d) ρ)
  refine ⟨{p | ∃ q : Par d × Par d, (p, q) ∈ {w : (LSCMetric (Space d) × LSCMetric (Space d)) × (Par d × Par d) | CS w.1.1.toExtMetric S₁ A₁ B₁ w.2.1.1 w.2.1.2 ∧ CS w.1.2.toExtMetric S₂ A₂ B₂ w.2.2.1 w.2.2.2 ∧
    ENNReal.ofReal α + ENNReal.ofReal β * ENNReal.ofReal w.2.2.2 + ENNReal.ofReal γ * ENNReal.ofReal w.2.1.2 < ⨅ n, ⨅ s : I, ⨅ t : I × cbox (0 : Space d) ρ, intDist w.1.2.toExtMetric (F n) (w.2.2.1 s) (w.2.1.1 t.1 + t.2.1)}},
    (Pj.of_meas ?_).exists, fun M N hM hN => ?_⟩
  · have h3 : Measurable fun w : Prs d × (Par d × Par d) => ENNReal.ofReal α + ENNReal.ofReal β * ENNReal.ofReal w.2.2.2 + ENNReal.ofReal γ * ENNReal.ofReal w.2.1.2 := by fun_prop
    have h4 := gap_curves (Z := Prs d × (Par d × Par d)) hF.cpt (N := fun w => w.1.2) (by fun_prop) (f := fun w => w.2.1.1) (g := fun w => w.2.2.1) (by fun_prop) (by fun_prop) ρ
    have h5 := closed_curve (Z := Prs d × (Par d × Par d)) (M := fun w => w.1.1) (by fun_prop) (q := fun w => w.2.1) (by fun_prop) h₁ h₁' h₁''
    have h6 := closed_curve (Z := Prs d × (Par d × Par d)) (M := fun w => w.1.2) (by fun_prop) (q := fun w => w.2.2) (by fun_prop) h₂ h₂' h₂''
    exact h5.inter (h6.inter (measurableSet_lt h3 h4))
  · have key : ∀ f g : C(I, Space d), (⨅ n, ⨅ s : I, ⨅ t : I × cbox (0 : Space d) ρ, intDist N.toExtMetric (F n) (g s) (f t.1 + t.2.1)) = intSetDist N.toExtMetric U (range g) (nb ρ (range f)) := fun f g => by
      rw [nb_range]; exact hF.gap_eq hN _ _
    simp only [mem_ofPred_eq, not_forall, not_le, key]
    constructor
    · rintro ⟨⟨⟨f, K⟩, ⟨g, L⟩⟩, h3, h4, h5⟩
      refine ⟨_, _, _, _, _, _, h3.cro, h4.cro, ?_⟩
      rw [tr_extend, tr_extend]
      exact lt_of_le_of_lt (by gcongr; exacts [h4.len_le, h3.len_le]) h5
    · rintro ⟨P, a, b, A, a', b', h3, h4, h5⟩
      obtain ⟨f, K, e, h6, h7, -⟩ := exists_par hM h3
      obtain ⟨g, L, e', h8, h9, -⟩ := exists_par hN h4
      refine ⟨((f, K), (g, L)), h6, h8, ?_⟩
      simp only [e, e']
      exact h5.trans_le (intSetDist_mono h9 (nb_mono le_rfl h7))

theorem ng_start {S₁ A₁ B₁ : Set (Space d)} (h₁ : IsClosed S₁) (h₁' : IsClosed A₁) (h₁'' : IsClosed B₁) {U K : Set (Space d)} (hU : IsOpen U) (hK : IsCompact K) (ρ α γ : ℝ) :
    Ng fun E G => ∀ (P : ℝ → Space d) (a b : ℝ), Cro E S₁ A₁ B₁ P a b → intSetDist G U K (nb ρ (tr P a b)) ≤ ENNReal.ofReal α + ENNReal.ofReal γ * E.len P a b := by
  obtain ⟨F, hF⟩ := exists_exh hU
  have := secondCountable_metrics (d := d)
  have := std_par (d := d)
  have := isCompact_iff_compactSpace.1 (isCompact_cbox (0 : Space d) ρ)
  have := isCompact_iff_compactSpace.1 hK
  refine ⟨{p | ∃ q : Par d, (p, q) ∈ {w : (LSCMetric (Space d) × LSCMetric (Space d)) × Par d | CS w.1.1.toExtMetric S₁ A₁ B₁ w.2.1 w.2.2 ∧
    ENNReal.ofReal α + ENNReal.ofReal γ * ENNReal.ofReal w.2.2 < ⨅ n, ⨅ s : K, ⨅ t : I × cbox (0 : Space d) ρ, intDist w.1.2.toExtMetric (F n) s (w.2.1 t.1 + t.2.1)}},
    (Pj.of_meas ?_).exists, fun M N hM hN => ?_⟩
  · have h3 : Measurable fun w : Prs d × Par d => ENNReal.ofReal α + ENNReal.ofReal γ * ENNReal.ofReal w.2.2 := by fun_prop
    have h4 := gap_set (Z := Prs d × Par d) hF.cpt (N := fun w => w.1.2) (by fun_prop) (f := fun w => w.2.1) (by fun_prop) hK ρ
    have h5 := closed_curve (Z := Prs d × Par d) (M := fun w => w.1.1) (by fun_prop) (q := fun w => w.2) (by fun_prop) h₁ h₁' h₁''
    exact h5.inter (measurableSet_lt h3 h4)
  · have key : ∀ f : C(I, Space d), (⨅ n, ⨅ s : K, ⨅ t : I × cbox (0 : Space d) ρ, intDist N.toExtMetric (F n) s (f t.1 + t.2.1)) = intSetDist N.toExtMetric U K (nb ρ (range f)) := fun f => by
      have h := hF.gap_eq hN (Subtype.val : K → Space d) fun p : I × cbox (0 : Space d) ρ => f p.1 + p.2.1
      rwa [Subtype.range_val, ← nb_range] at h
    simp only [mem_ofPred_eq, not_forall, not_le, key]
    constructor
    · rintro ⟨⟨f, L⟩, h3, h5⟩
      refine ⟨_, _, _, h3.cro, ?_⟩
      rw [tr_extend]
      exact lt_of_le_of_lt (by gcongr; exact h3.len_le) h5
    · rintro ⟨P, a, b, h3, h5⟩
      obtain ⟨f, K, e, h6, h7, -⟩ := exists_par hM h3
      refine ⟨(f, K), h6, ?_⟩
      simp only [e]
      exact h5.trans_le (intSetDist_mono Subset.rfl (nb_mono le_rfl h7))

/-! ### The conditions of the tests -/

theorem nb_zero (A : Set (Space d)) : nb 0 A = A := by
  refine Subset.antisymm ?_ (self_subset_nb le_rfl A)
  rintro x ⟨y, hy, hx⟩
  have : x = y := by ext i; exact sub_eq_zero.1 (abs_nonpos_iff.1 (hx i))
  rwa [this]

/-- joining of arms -/
theorem ng_arm (z : Space d) (r ρ α β γ : ℝ) : Ng fun E G => ∀ (P : ℝ → Space d) (a b : ℝ) (A : ℝ → Space d) (a' b' : ℝ), IsArm E z r P a b → IsArm G z r A a' b' →
      intSetDist G (buf z r) (tr A a' b') (nb ρ (tr P a b)) ≤ ENNReal.ofReal α + ENNReal.ofReal β * G.len A a' b' + ENNReal.ofReal γ * E.len P a b := by
  simp only [isArm_iff]
  exact ng_join (isCompact_shl _ _).isClosed (isCompact_lsph _ _).isClosed (isCompact_lsph _ _).isClosed (isCompact_shl _ _).isClosed (isCompact_lsph _ _).isClosed (isCompact_lsph _ _).isClosed (isOpen_buf _ _) ρ α β γ

theorem ng_mixed (z : Space d) (r C ρ : ℝ) : Ng fun E G => MixedContact E G 1 z r C ρ := (ng_arm z r ρ 0 C C).congr fun E G => by
  unfold MixedContact
  simp only [ENNReal.ofReal_zero, zero_add, ENNReal.ofReal_one, one_mul, mul_add]

theorem ng_contact (z : Space d) (r C : ℝ) : Ng fun E _ => Contact E z r C := (ng_arm z r 0 0 C C).left.congr fun E _ => by
  simp only [ENNReal.ofReal_zero, zero_add, nb_zero, Contact, mul_add]
  exact ⟨fun h P a b P' a' b' h1 h2 => h _ _ _ _ _ _ h2 h1, fun h P a b P' a' b' h1 h2 => h _ _ _ _ _ _ h2 h1⟩

theorem ng_tau (H τ s ρ : ℝ) : Ng fun E G : ExtMetric (Space d) => Tau E G H τ s ρ := ng_arm 0 1 ρ H τ s

theorem isOpen_bufS : IsOpen (bufS d) := (HigherDimLFPP.DGZ.isOpen_obox _ _).sdiff (isCompact_cbox _ _).isClosed

theorem ng_startEv (H ρ : ℝ) : Ng fun E G : ExtMetric (Space d) => Start E G H ρ := by
  simp only [Start, isArm_iff]
  exact ng_start (isCompact_shl _ _).isClosed (isCompact_lsph _ _).isClosed (isCompact_lsph _ _).isClosed isOpen_bufS (isCompact_cbox _ _) ρ H H

theorem ng_root (H τ : ℝ) : Ng fun E _ : ExtMetric (Space d) => RootOK E H τ := by
  refine Ng.and (Q := fun E _ => ∀ (P : ℝ → Space d) (a b : ℝ), IsArm E 0 1 P a b → ENNReal.ofReal H⁻¹ ≤ E.len P a b) ?_ ((ng_arm 0 32 0 H τ τ).left.congr fun E _ => ?_)
  · refine (ng_ge (exh_compact (isCompact_shl (0 : Space d) 1)) (isCompact_lsph 0 1) (isCompact_lsph 0 (2 * 1)) (ENNReal.ofReal H⁻¹)).congr fun E _ => ⟨fun h P a b hP => ?_, fun h => ?_⟩
    · exact h.trans ((iInf₂_le _ hP.left).trans ((iInf₂_le _ hP.right).trans (Proofs.intDist_le_len hP.curve hP.mapsTo)))
    · refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => le_of_forall_gt fun c hc => ?_
      obtain ⟨P, l, hP, rfl, rfl, hl⟩ := exists_finCurve hc
      exact (h P 0 l ⟨hP, hx, hy⟩).trans_lt hl
  · simp only [nb_zero, mul_add, add_assoc]

theorem countable_solidCtr : (solidCtr d).Countable := by
  refine (countable_range fun k : Fin d → ℤ => (WithLp.toLp 2 fun i => (k i / 16 : ℝ) : Space d)).mono ?_
  rintro w ⟨⟨k, hk⟩, -⟩
  exact ⟨k, by ext i; simp [hk i]⟩

theorem ng_half (Λ : ℝ) : Ng fun E _ : ExtMetric (Space d) => Half E Λ := by
  have := (countable_solidCtr (d := d)).to_subtype
  obtain ⟨F, hF⟩ := exists_exh (isOpen_buf (0 : Space d) 1)
  have hs := exh_compact (isCompact_shl (0 : Space d) 1)
  refine (((ng_ge hs (isCompact_lsph 0 1) (isCompact_lsph 0 2) (ENNReal.ofReal Λ⁻¹)).and (ng_le hs (isCompact_lsph 0 1) (isCompact_lsph 0 2) (ENNReal.ofReal Λ))).and
    ((Ng.all fun w : solidCtr d => Ng.all fun w' : solidCtr d => ng_le hF (isCompact_cbox w.1 (1 / 16)) (isCompact_cbox w'.1 (1 / 16)) (ENNReal.ofReal Λ)).and (ng_contact 0 1 Λ))).congr fun E _ => ?_
  exact ⟨fun h => ⟨h.1.1, h.1.2, fun w hw w' hw' => h.2.1 ⟨w, hw⟩ ⟨w', hw'⟩, h.2.2⟩, fun h => ⟨⟨h.1, h.2⟩, fun w w' => h.3 _ w.2 _ w'.2, h.4⟩⟩

/-! ### Local match -/

/-- a compact set joined to a compact set at a finite cost contains a shortest curve -/
theorem exists_min {E : ExtMetric (Space d)} {M : LSCMetric (Space d)} (hE : E = M.toExtMetric) (hM : IsLocallyRegular E) {K A B : Set (Space d)} (hK : IsCompact K) (hA : IsCompact A) (hB : IsCompact B) {c : ℝ≥0∞} (hc : c ≠ ∞) (h : intSetDist E K A B ≤ c) :
    ∃ (P : ℝ → Space d) (a b : ℝ), FinCurve E K P a b ∧ P a ∈ A ∧ P b ∈ B ∧ E.len P a b ≤ c := by
  subst hE
  have h1 : (A ×ˢ B).Nonempty := by
    by_contra h2
    have h3 : intSetDist M.toExtMetric K A B = ∞ := by
      refine top_le_iff.1 (le_iInf₂ fun x hx => le_iInf₂ fun y hy => absurd ⟨(x, y), hx, hy⟩ h2)
    exact hc (top_le_iff.1 (h3 ▸ h))
  have h2 : LowerSemicontinuous fun p : Space d × Space d => intDist M.toExtMetric K p.1 p.2 := (lsc_internal_joint hK).comp (g := fun p : Space d × Space d => (M, p)) (by fun_prop)
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hm⟩ := (h2.lowerSemicontinuousOn _).exists_isMinOn h1 (hA.prod hB)
  have h3 : intDist M.toExtMetric K x y ≤ c := (le_iInf₂ fun x' hx' => le_iInf₂ fun y' hy' => hm (mk_mem_prod hx' hy')).trans h
  obtain ⟨P, a, b, hP, hPK, rfl, rfl, hl⟩ := exists_geodesic_compact hM hK (h3.trans_lt hc.lt_top)
  exact ⟨P, a, b, ⟨hP, hl ▸ ne_top_of_le_ne_top hc h3, hPK⟩, hx, hy, hl.le.trans h3⟩

theorem ng_lm (cap η ζ : ℝ) : Ng fun E G : ExtMetric (Space d) => LocalMatch E G 1 1 0 1 cap η ζ := by
  obtain ⟨F, hF⟩ := exists_exh (isOpen_buf (0 : Space d) 1)
  have := secondCountable_metrics (d := d)
  have := std_par (d := d)
  have := isCompact_iff_compactSpace.1 (isCompact_cbox (0 : Space d) (η * 1))
  refine ⟨{p | ∃ q : Par d, (p, q) ∈ {w : (LSCMetric (Space d) × LSCMetric (Space d)) × Par d | CS w.1.1.toExtMetric (shl 0 1) (lsph 0 1) (lsph 0 (2 * 1)) w.2.1 w.2.2 ∧ ENNReal.ofReal w.2.2 ≤ ENNReal.ofReal (cap * 1) ∧
    ∀ n : ℕ, ENNReal.ofReal ((1 + ζ) * (1 / 1)) * ENNReal.ofReal w.2.2 + ENNReal.ofReal (ζ * 1) < ⨅ _ : ℕ, ⨅ s : cbox (0 : Space d) (η * 1), ⨅ t : cbox (0 : Space d) (η * 1), intDist w.1.2.toExtMetric (F n) (w.2.1 0 + s.1) (w.2.1 1 + t.1)}},
    (Pj.of_meas ?_).exists, fun M N hM hN => ?_⟩
  · have h3 : Measurable fun w : Prs d × Par d => ENNReal.ofReal ((1 + ζ) * (1 / 1)) * ENNReal.ofReal w.2.2 + ENNReal.ofReal (ζ * 1) := by fun_prop
    have h4 := fun n => gap_ends (Z := Prs d × Par d) (hF.cpt n) (N := fun w => w.1.2) (by fun_prop) (f := fun w => w.2.1) (by fun_prop) (η * 1)
    have h5 := closed_curve (Z := Prs d × Par d) (M := fun w => w.1.1) (by fun_prop) (q := fun w => w.2) (by fun_prop) (isCompact_shl (0 : Space d) 1).isClosed (isCompact_lsph 0 1).isClosed (isCompact_lsph 0 (2 * 1)).isClosed
    have h6 : MeasurableSet {w : Prs d × Par d | ENNReal.ofReal w.2.2 ≤ ENNReal.ofReal (cap * 1)} := measurableSet_le (by fun_prop) measurable_const
    have h7 := MeasurableSet.iInter fun n => measurableSet_lt h3 (h4 n)
    rw [← ofPred_forall] at h7
    exact h5.inter (h6.inter h7)
  · have hr : ∀ x : Space d, range (fun s : cbox (0 : Space d) (η * 1) => x + s.1) = cbox x (η * 1) := fun x => by
      ext y
      exact ⟨by rintro ⟨⟨s, hs⟩, rfl⟩; exact fun i => by simpa using hs i, fun hy => ⟨⟨y - x, fun i => by simpa using hy i⟩, by simp⟩⟩
    have key : ∀ (f : C(I, Space d)) (n : ℕ), (⨅ _ : ℕ, ⨅ s : cbox (0 : Space d) (η * 1), ⨅ t : cbox (0 : Space d) (η * 1), intDist N.toExtMetric (F n) (f 0 + s.1) (f 1 + t.1)) = intSetDist N.toExtMetric (F n) (cbox (f 0) (η * 1)) (cbox (f 1) (η * 1)) := fun f n => by
      rw [← hr (f 0), ← hr (f 1)]; exact (exh_compact (hF.cpt n)).gap_eq hN (fun s : cbox (0 : Space d) (η * 1) => f 0 + s.1) fun t : cbox (0 : Space d) (η * 1) => f 1 + t.1
    simp only [mem_ofPred_eq, key]
    constructor
    · rintro ⟨⟨f, K⟩, h3, h4, h5⟩ H
      obtain ⟨P, a, b, h6, h7, h8, h9⟩ := H _ _ _ (isArm_iff.2 h3.cro) (h3.len_le.trans h4)
      rw [IccExtend_left] at h7
      rw [IccExtend_right] at h8
      obtain ⟨n, hn⟩ := hF.exh _ (isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hN h6.curve)) (image_subset_iff.2 h6.mapsTo)
      refine absurd (h5 n) (not_lt.2 ?_)
      refine (iInf₂_le _ h7).trans ((iInf₂_le _ h8).trans ((Proofs.intDist_le_len h6.curve (image_subset_iff.1 hn)).trans (h9.trans ?_)))
      gcongr; exact h3.len_le
    · intro H
      simp only [LocalMatch, not_forall] at H
      obtain ⟨P, a, b, h3, h4, h5⟩ := H
      obtain ⟨f, K, e, h6, -, h7, h8⟩ := exists_par hM (isArm_iff.1 h3)
      refine ⟨(f, K), h6, ?_, fun n => ?_⟩
      · simpa only [e] using h4
      · simp only [e]
        by_contra h9
        obtain ⟨P', a', b', h10, h11, h12, h13⟩ := exists_min rfl hN (hF.cpt n) (isCompact_cbox _ _) (isCompact_cbox _ _) (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h3.finite, ENNReal.ofReal_ne_top⟩) (not_lt.1 h9)
        rw [h7] at h11
        rw [h8] at h12
        exact h5 ⟨P', a', b', ⟨h10.1, h10.2, h10.3.mono_right (hF.sub n)⟩, h11, h12, h13⟩

/-! ### Junctions -/

theorem ng_junc (η C : ℝ) (N : ℕ) : Ng fun E _ : ExtMetric (Space d) => JuncOK E η C N := by
  -- the choices of centres and radii
  let ι : Type := Fin N → (Fin d → ℚ) × ℚ
  let w : ι → Fin N → Space d := fun c i => WithLp.toLp 2 fun k => ((c i).1 k : ℝ)
  let r : ι → Fin N → ℝ := fun c i => ((c i).2 : ℝ)
  let geo : ι → Space d → Prop := fun c x => (∀ i, 3 * η ≤ r c i ∧ x ∈ cbox (w c i) (r c i / 10) ∧ buf (w c i) (r c i) ⊆ cbox x (1 / 40)) ∧ Pairwise fun i k => Disjoint (buf (w c i) (r c i)) (buf (w c k) (r c k))
  have hgeo : ∀ c, MeasurableSet {x | geo c x} := fun c => by
    have h1 : ∀ i, IsClosed {x : Space d | buf (w c i) (r c i) ⊆ cbox x (1 / 40)} := fun i => by
      have e : {x : Space d | buf (w c i) (r c i) ⊆ cbox x (1 / 40)} = ⋂ y ∈ buf (w c i) (r c i), cbox y (1 / 40) := by
        ext x
        simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h y hy k => by rw [abs_sub_comm]; exact h hy k, fun h y hy k => by rw [abs_sub_comm]; exact h y hy k⟩
      rw [e]; exact isClosed_biInter fun y _ => (isCompact_cbox _ _).isClosed
    have h2 : {x | geo c x} = (⋂ i, {_x | 3 * η ≤ r c i} ∩ (cbox (w c i) (r c i / 10) ∩ {x : Space d | buf (w c i) (r c i) ⊆ cbox x (1 / 40)})) ∩ {_x | Pairwise fun i k => Disjoint (buf (w c i) (r c i)) (buf (w c k) (r c k))} := by
      ext x; simp only [geo, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [h2]
    exact (MeasurableSet.iInter fun i => (MeasurableSet.const _).inter ((isCompact_cbox _ _).isClosed.measurableSet.inter (h1 i).measurableSet)).inter (.const _)
  choose S hS hS' using fun c : ι => Ng.all fun i : Fin N => ng_contact (w c i) (r c i) C
  refine ⟨{p | ∃ x : Space d, (p, x) ∈ (Prod.snd ⁻¹' shl (0 : Space d) 1) ∩ ⋂ c, (Prod.snd ⁻¹' {x | geo c x})ᶜ ∪ Prod.fst ⁻¹' S c}, Pj.exists (.inter (.of_meas (measurable_snd (isCompact_shl _ _).isClosed.measurableSet)) (.iInter fun c => .union (.of_meas (measurable_snd (hgeo c)).compl) ((hS c).preimage measurable_fst))), fun M M' hM hM' => ?_⟩
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_union, mem_compl_iff, hS' _ M M' hM hM']
  constructor
  · rintro ⟨x, hx, h⟩ H
    obtain ⟨u, ρ, h1, h2, h3⟩ := H x hx
    choose k hk using fun i => (h3 i).1
    choose s hs using fun i => (h3 i).2
    let c : ι := fun i => (k i, s i)
    have e1 : w c = u := funext fun i => by ext j; exact (hk i j).symm
    have e2 : r c = ρ := funext fun i => (hs i).symm
    have h4 := h c
    simp only [geo, e1, e2] at h4
    rcases h4 with h4 | h4
    · exact h4 ⟨fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2.1⟩, h2⟩
    · exact h4 fun i => (h1 i).2.2.2
  · intro H
    simp only [JuncOK, not_forall] at H
    obtain ⟨x, hx, H⟩ := H
    refine ⟨x, hx, fun c => ?_⟩
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact H ⟨w c, r c, fun i => ⟨(h.1.1 i).1, (h.1.1 i).2.1, (h.1.1 i).2.2, h.2 i⟩, h.1.2, fun i => ⟨fun k => ⟨_, rfl⟩, _, rfl⟩⟩

/-! ### All tests -/

/-- **Every test is a measurable condition on the pair of metrics.** -/
theorem ng_on : ∀ (t : Tst) (v : ℝ), Ng fun E G : ExtMetric (Space d) => t.On v E G
  | .pkg Λ, v => ((ng_half Λ).and ((ng_half Λ).swap.and ((ng_mixed 0 1 Λ (gap v)).and (ng_mixed 0 1 Λ (gap v)).swap))).congr fun _ _ => ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩
  | .tau H τ, v => (((ng_tau H τ τ 0).left.and (ng_tau H τ τ 0).right).and (((ng_tau H τ H (gap (v / 2))).and (ng_tau H τ H (gap (v / 2))).swap).and ((ng_startEv H (gap (v / 2))).and (ng_startEv H (gap (v / 2))).swap))).congr
      fun _ _ => ⟨fun h => ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩, fun h => ⟨⟨h.1, h.2⟩, ⟨h.3, h.4⟩, h.5, h.6⟩⟩
  | .root H τ, _ => (ng_root H τ).and (ng_root H τ).swap
  | .junc η C N, _ => (ng_junc η C N).and (ng_junc η C N).swap
  | .lm cap η ζ, _ => (ng_lm cap η ζ).and (ng_lm cap η ζ).swap
  | .and t t', v => (ng_on t v).and (ng_on t' v)

/-- a universally measurable set of pairs which is the test, for locally regular metrics -/
theorem on_uMeas (t : Tst) (v : ℝ) : ∃ R : Set (LSCMetric (Space d) × LSCMetric (Space d)), LQGMetric.UMeasurableSet R ∧ ∀ M N : LSCMetric (Space d), IsLocallyRegular M.toExtMetric → IsLocallyRegular N.toExtMetric → ((M, N) ∈ R ↔ t.On v M.toExtMetric N.toExtMetric) := by
  have := AllChargeCovariance.Pul.std_lscMetric (d := d)
  obtain ⟨S, h1, h2⟩ := ng_on (d := d) t v
  exact ⟨Sᶜ, h1.uMeas.compl, fun M N hM hN => by rw [mem_compl_iff, h2 M N hM hN, not_not]⟩

end AlmostSureLFPP.Evf
