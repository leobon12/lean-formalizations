import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# A countable epigraph topology

General-domain adaptation of the hit/miss construction in
`SupercriticalLQGUniqueness.Uniqueness.Toolkit.CountableBase.FellBase` and
`SupercriticalLQGUniqueness.B2.LscTop`. This supplies Lemma A.4 (p. 100) of
*Existence and uniqueness of positive-Q log-correlated metrics in dimension d ≥ 3*.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ENNReal

namespace PositiveQMetric.Appendix

/-- The nonnegative extended-valued lower-semicontinuous functions of Lemma A.4. -/
def EpigraphFun (X : Type*) [TopologicalSpace X] :=
  {f : X → ℝ≥0∞ // LowerSemicontinuous f}

namespace EpigraphFun

variable {X : Type*} [TopologicalSpace X]

instance : CoeFun (EpigraphFun X) (fun _ => X → ℝ≥0∞) := ⟨fun f => f.1⟩

@[ext] theorem ext {f g : EpigraphFun X} (h : ∀ x, f x = g x) : f = g :=
  Subtype.ext (funext h)

/-- The two exact clauses (1.1)–(1.2), including infinite values. -/
def EpiConverges (F : ℕ → EpigraphFun X) (f : EpigraphFun X) : Prop :=
  (∀ (p : ℕ → X) (q : X), Tendsto p atTop (𝓝 q) →
    f q ≤ liminf (fun n => F n (p n)) atTop) ∧
  ∀ q : X, ∃ p : ℕ → X, Tendsto p atTop (𝓝 q) ∧
    Tendsto (fun n => F n (p n)) atTop (𝓝 (f q))

/-- The hit test of the epigraph topology. -/
def hit (O : Set X) (r : ℝ≥0∞) : Set (EpigraphFun X) :=
  {f | ∃ x ∈ O, f x < r}

/-- The compact miss test of the epigraph topology. -/
def miss (K : Set X) (r : ℝ≥0∞) : Set (EpigraphFun X) :=
  {f | ∀ x ∈ K, r < f x}

/-- A countable order-dense set of finite positive thresholds. -/
def thresholds : Set ℝ≥0∞ := ENNReal.exists_countable_dense_no_zero_top.choose

private theorem thresholds_countable : thresholds.Countable :=
  ENNReal.exists_countable_dense_no_zero_top.choose_spec.1

private theorem thresholds_dense : Dense thresholds :=
  ENNReal.exists_countable_dense_no_zero_top.choose_spec.2.1

private theorem threshold_between {a b : ℝ≥0∞} (h : a < b) :
    ∃ r ∈ thresholds, a < r ∧ r < b := by
  exact thresholds_dense.exists_between h

section LocalBase

variable [LocallyCompactSpace X] [SecondCountableTopology X]

private def basisExhaustion (U : countableBasis X) : CompactExhaustion U.1 := by
  have : LocallyCompactSpace U.1 := (isOpen_of_mem_countableBasis U.2).locallyCompactSpace
  exact CompactExhaustion.choice U.1

/-- Compact exhaustions of the members of a countable open basis. -/
def spatialCompacts : Set (Set X) :=
  ⋃ U : countableBasis X, Set.range fun n =>
    (↑) '' (basisExhaustion U n : Set U.1)

private theorem spatialCompacts_countable : (spatialCompacts (X := X)).Countable :=
  Set.countable_iUnion fun _ => Set.countable_range _

private theorem spatialCompacts_isCompact {K : Set X}
    (hK : K ∈ spatialCompacts (X := X)) : IsCompact K := by
  simp only [spatialCompacts, Set.mem_iUnion, Set.mem_range] at hK
  obtain ⟨U, n, rfl⟩ := hK
  exact ((basisExhaustion U).isCompact n).image continuous_subtype_val

private theorem spatialCompacts_local (q : X) (V : Set X) (hV : IsOpen V) (hqV : q ∈ V) :
    ∃ K ∈ spatialCompacts (X := X), K ∈ 𝓝 q ∧ K ⊆ V := by
  obtain ⟨U, hU, hqU, hUV⟩ := (isBasis_countableBasis X).isOpen_iff.mp hV q hqV
  let u : countableBasis X := ⟨U, hU⟩
  let q' : U := ⟨q, hqU⟩
  obtain ⟨n, hn⟩ := (basisExhaustion u).exists_mem_nhds q'
  refine ⟨(↑) '' (basisExhaustion u n : Set U),
    Set.mem_iUnion.2 ⟨u, Set.mem_range_self n⟩, ?_, ?_⟩
  · rw [← map_nhds_subtype_coe_eq_nhds hqU]
    · exact image_mem_map hn
    · exact (isOpen_of_mem_countableBasis hU).mem_nhds hqU
  · rintro _ ⟨x, _, rfl⟩
    exact hUV x.2

/-- A literal countable subbasis for the epigraph topology of Lemma A.4. -/
def tests : Set (Set (EpigraphFun X)) :=
  Set.range (fun z : countableBasis X × thresholds => hit z.1.1 z.2.1) ∪
  Set.range (fun z : spatialCompacts (X := X) × thresholds => miss z.1.1 z.2.1)

private theorem tests_countable : (tests (X := X)).Countable := by
  let : Countable thresholds := thresholds_countable.to_subtype
  let : Countable (spatialCompacts (X := X)) := spatialCompacts_countable.to_subtype
  exact (Set.countable_range _).union (Set.countable_range _)

/-- The countable hit/miss topology used to formalize Lemma A.4. -/
instance instTopologicalSpace : TopologicalSpace (EpigraphFun X) :=
  generateFrom tests

instance instSecondCountableTopology : SecondCountableTopology (EpigraphFun X) :=
  SecondCountableTopology.mk' tests_countable

private theorem isOpen_basis_hit {O : Set X} (hO : O ∈ countableBasis X)
    {r : ℝ≥0∞} (hr : r ∈ thresholds) : IsOpen (hit O r) :=
  isOpen_generateFrom_of_mem (Or.inl ⟨(⟨O, hO⟩, ⟨r, hr⟩), rfl⟩)

private theorem isOpen_basis_miss {K : Set X} (hK : K ∈ spatialCompacts (X := X))
    {r : ℝ≥0∞} (hr : r ∈ thresholds) : IsOpen (miss K r) :=
  isOpen_generateFrom_of_mem (Or.inr ⟨(⟨K, hK⟩, ⟨r, hr⟩), rfl⟩)

/-- Lemma A.4, lower-limit direction of (1.1). -/
theorem le_liminf_of_tendsto {F : ℕ → EpigraphFun X} {f : EpigraphFun X}
    (hF : Tendsto F atTop (𝓝 f)) (p : ℕ → X) (q : X)
    (hp : Tendsto p atTop (𝓝 q)) :
    f q ≤ liminf (fun n => F n (p n)) atTop := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r, hr, hrlo, hrhi⟩ := threshold_between hlt
  obtain ⟨K, hKS, hKq, hKV⟩ :=
    spatialCompacts_local q _ (f.2.isOpen_preimage r) hrhi
  have hfK : f ∈ miss K r := fun x hx => hKV hx
  have hev : ∀ᶠ n in atTop, r ≤ F n (p n) := by
    filter_upwards [hF ((isOpen_basis_miss hKS hr).mem_nhds hfK), hp hKq] with n hn1 hn2
    exact (hn1 (p n) hn2).le
  exact absurd (le_liminf_of_le (by isBoundedDefault) hev) (not_le.2 hrlo)

/-- Lemma A.4, recovery direction of (1.2), including an infinite limit. -/
theorem recovery_of_tendsto {F : ℕ → EpigraphFun X} {f : EpigraphFun X}
    (hF : Tendsto F atTop (𝓝 f)) (q : X) :
    ∃ p : ℕ → X, Tendsto p atTop (𝓝 q) ∧
      Tendsto (fun n => F n (p n)) atTop (𝓝 (f q)) := by
  classical
  have hi := le_liminf_of_tendsto hF
  by_cases htop : f q = ⊤
  · refine ⟨fun _ => q, tendsto_const_nhds, ?_⟩
    have h1 := hi (fun _ => q) q tendsto_const_nhds
    rw [htop] at h1 ⊢
    exact tendsto_of_le_liminf_of_limsup_le h1 le_top
  obtain ⟨s, -, hs_mem, hs_lim⟩ :=
    exists_seq_strictAnti_tendsto' (lt_top_iff_ne_top.2 htop)
  obtain ⟨O, hO⟩ := (𝓝 q).exists_antitone_basis
  let P : ℕ → ℕ → Prop := fun n k => ∃ x ∈ O k, F n x < s k
  have hPev : ∀ k, ∀ᶠ n in atTop, P n k := by
    intro k
    obtain ⟨U, hUB, hqU, hUO⟩ := (isBasis_countableBasis X).mem_nhds_iff.1 (hO.mem k)
    obtain ⟨r, hr, hfr, hrs⟩ := threshold_between (hs_mem k).1
    have hfU : f ∈ hit U r := ⟨q, hqU, hfr⟩
    filter_upwards [hF ((isOpen_basis_hit hUB hr).mem_nhds hfU)] with n ⟨x, hxU, hxr⟩
    exact ⟨x, hUO hxU, hxr.trans hrs⟩
  let ρ : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  have hρ : Tendsto ρ atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [hPev K, eventually_ge_atTop K] with n hn hKn
    exact Nat.le_findGreatest hKn hn
  have hPρ : ∀ᶠ n in atTop, P n (ρ n) := by
    filter_upwards [hPev 0] with n hn
    exact Nat.findGreatest_spec (Nat.zero_le n) hn
  let x : ℕ → X := fun n => if h : P n (ρ n) then h.choose else q
  have hxP : ∀ᶠ n in atTop, x n ∈ O (ρ n) ∧ F n (x n) < s (ρ n) := by
    filter_upwards [hPρ] with n hn
    simp only [x, dite_eq_left hn]
    exact hn.choose_spec
  have hx : Tendsto x atTop (𝓝 q) := by
    refine hO.1.tendsto_right_iff.2 fun K _ => ?_
    filter_upwards [hxP, hρ.eventually_ge_atTop K] with n hn hKn
    exact hO.2 hKn hn.1
  refine ⟨x, hx, tendsto_of_le_liminf_of_limsup_le (hi x q hx) ?_⟩
  calc limsup (fun n => F n (x n)) atTop ≤ limsup (fun n => s (ρ n)) atTop :=
        limsup_le_limsup (hxP.mono fun n hn => hn.2.le)
    _ = f q := (hs_lim.comp hρ).limsup_eq

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- The lower-limit and recovery criterion is preserved by subsequences. -/
theorem EpiConverges.comp_strictMono {F : ℕ → EpigraphFun X} {f : EpigraphFun X}
    (hF : EpiConverges F f) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    EpiConverges (F ∘ φ) f := by
  classical
  refine ⟨fun p q hp => ?_, fun q => ?_⟩
  · let p' : ℕ → X := fun n => if h : ∃ k, φ k = n then p (Nat.find h) else q
    have hp'φ : ∀ k, p' (φ k) = p k := by
      intro k
      have h : ∃ j, φ j = φ k := ⟨k, rfl⟩
      simp only [p', dite_eq_left h]
      exact congrArg p (hφ.injective (Nat.find_spec h))
    have hp' : Tendsto p' atTop (𝓝 q) := by
      refine tendsto_nhds.2 fun s hs hqs => ?_
      obtain ⟨K, hK⟩ := eventually_atTop.1 (hp (hs.mem_nhds hqs))
      refine eventually_atTop.2 ⟨φ K, fun n hn => ?_⟩
      by_cases h : ∃ k, φ k = n
      · have hk : φ (Nat.find h) = n := Nat.find_spec h
        have hK' : K ≤ Nat.find h := hφ.le_iff_le.1 (hn.trans_eq hk.symm)
        simpa only [p', Set.mem_preimage, dite_eq_left h] using hK _ hK'
      · simpa only [p', Set.mem_preimage, dite_eq_right h] using hqs
    calc f q ≤ liminf (fun n => F n (p' n)) atTop := hF.1 p' q hp'
      _ ≤ liminf (fun n => F n (p' n)) (map φ atTop) :=
          liminf_le_liminf_of_le hφ.tendsto_atTop
      _ = liminf (fun k => (F ∘ φ) k (p k)) atTop := by
          rw [← liminf_comp]
          simp only [Function.comp_def, hp'φ]
  · obtain ⟨p, hp, hFp⟩ := hF.2 q
    exact ⟨p ∘ φ, hp.comp hφ.tendsto_atTop, hFp.comp hφ.tendsto_atTop⟩

/-- Lemma A.4: the two conditions (1.1)–(1.2) imply epigraph convergence. -/
theorem tendsto_of_epiConverges {F : ℕ → EpigraphFun X} {f : EpigraphFun X}
    (hF : EpiConverges F f) : Tendsto F atTop (𝓝 f) := by
  change Tendsto F atTop (@nhds _ (generateFrom tests) f)
  rw [tendsto_nhds_generateFrom_iff]
  rintro t (⟨⟨⟨O, hO⟩, r⟩, rfl⟩ | ⟨⟨⟨K, hK⟩, r⟩, rfl⟩) hft
  · obtain ⟨q, hqO, hq⟩ := hft
    obtain ⟨p, hp, hFp⟩ := hF.2 q
    filter_upwards [hp ((isOpen_of_mem_countableBasis hO).mem_nhds hqO),
      hFp (gt_mem_nhds hq)] with n hn1 hn2
    exact ⟨p n, hn1, hn2⟩
  · by_contra hne
    change ¬ ∀ᶠ n in atTop, F n ∈ miss K r at hne
    rw [not_eventually] at hne
    simp only [miss, Set.mem_ofPred_eq, not_forall, not_lt] at hne
    obtain ⟨φ, hφ, hFφ⟩ := extraction_of_frequently_atTop hne
    choose q hqK hq using hFφ
    obtain ⟨q₀, hq₀K, ψ, hψ, hqψ⟩ := (spatialCompacts_isCompact hK).tendsto_subseq hqK
    have h1 := (hF.comp_strictMono (hφ.comp hψ)).1 (q ∘ ψ) q₀ hqψ
    have h2 : liminf (fun n => F ((φ ∘ ψ) n) ((q ∘ ψ) n)) atTop ≤ r :=
      liminf_le_of_frequently_le' (Frequently.of_forall fun n => hq (ψ n))
    exact absurd (h1.trans h2) (not_le.2 (hft q₀ hq₀K))

/-- Lemma A.4: epigraph convergence is exactly (1.1)–(1.2). -/
theorem tendsto_iff_epiConverges {F : ℕ → EpigraphFun X} {f : EpigraphFun X} :
    Tendsto F atTop (𝓝 f) ↔ EpiConverges F f :=
  ⟨fun h => ⟨le_liminf_of_tendsto h, recovery_of_tendsto h⟩, tendsto_of_epiConverges⟩

/-- Open hit tests with arbitrary open spatial sets and arbitrary thresholds. -/
theorem isOpen_hit {O : Set X} (hO : IsOpen O) (r : ℝ≥0∞) : IsOpen (hit O r) := by
  rw [← isClosed_compl_iff]
  apply IsSeqClosed.isClosed
  intro F f hF hlim
  rintro ⟨x, hxO, hfx⟩
  obtain ⟨p, hp, hFp⟩ := recovery_of_tendsto hlim x
  have hev : ∀ᶠ n in atTop, p n ∈ O ∧ F n (p n) < r := by
    filter_upwards [hp (hO.mem_nhds hxO), hFp (gt_mem_nhds hfx)] with n hn1 hn2
    exact ⟨hn1, hn2⟩
  obtain ⟨n, hn1, hn2⟩ := hev.exists
  exact hF n ⟨p n, hn1, hn2⟩

/-- Open miss tests with arbitrary compact spatial sets and arbitrary thresholds. -/
theorem isOpen_miss {K : Set X} (hK : IsCompact K) (r : ℝ≥0∞) : IsOpen (miss K r) := by
  rw [← isClosed_compl_iff]
  apply IsSeqClosed.isClosed
  intro F f hF hlim hf
  have hbad : ∀ n, ∃ x ∈ K, F n x ≤ r := by
    intro n
    simpa only [Set.mem_compl_iff, miss, Set.mem_ofPred_eq, not_forall, not_imp, not_lt, exists_prop]
      using hF n
  choose q hqK hq using hbad
  obtain ⟨q₀, hq₀K, φ, hφ, hqφ⟩ := hK.tendsto_subseq hqK
  have h1 := le_liminf_of_tendsto (hlim.comp hφ.tendsto_atTop) (q ∘ φ) q₀ hqφ
  have h2 : liminf (fun n => F (φ n) ((q ∘ φ) n)) atTop ≤ r :=
    liminf_le_of_frequently_le' (Frequently.of_forall fun n => hq (φ n))
  exact absurd (h1.trans h2) (not_le.2 (hf q₀ hq₀K))


private theorem exists_open_separating {f g : EpigraphFun X} {q : X} (h : f q < g q) :
    ∃ u v : Set (EpigraphFun X), IsOpen u ∧ IsOpen v ∧
      f ∈ u ∧ g ∈ v ∧ Disjoint u v := by
  obtain ⟨s, hfs, hsg⟩ := exists_between h
  obtain ⟨K, hK, hqK, hKV⟩ :=
    exists_compact_subset (g.2.isOpen_preimage s) (show q ∈ g.1 ⁻¹' Ioi s from hsg)
  refine ⟨hit (interior K) s, miss K s, isOpen_hit isOpen_interior s,
    isOpen_miss hK s, ⟨q, hqK, hfs⟩, fun x hx => hKV hx, ?_⟩
  rw [Set.disjoint_left]
  rintro k ⟨x, hx, hkx⟩ hk
  exact lt_asymm hkx (hk x (interior_subset hx))

instance instT2Space : T2Space (EpigraphFun X) := by
  refine ⟨fun f g hfg => ?_⟩
  have hne : ∃ q, f q ≠ g q := by
    by_contra hc
    push Not at hc
    exact hfg (ext hc)
  obtain ⟨q, hq⟩ := hne
  rcases hq.lt_or_gt with h | h
  · exact exists_open_separating h
  · obtain ⟨u, v, hu, hv, hgu, hfv, huv⟩ := exists_open_separating h
    exact ⟨v, u, hv, hu, hfv, hgu, huv.symm⟩

private theorem disjoint_nhdsSet_compl_hit {O : Set X} (hO : IsOpen O)
    {s : ℝ≥0∞} {f : EpigraphFun X} (hf : f ∈ hit O s) :
    Disjoint (𝓝ˢ (hit O s)ᶜ) (𝓝 f) := by
  obtain ⟨q, hqO, hfq⟩ := hf
  obtain ⟨s', hfs', hs's⟩ := exists_between hfq
  obtain ⟨K, hK, hqK, hKO⟩ := exists_compact_subset hO hqO
  refine Filter.disjoint_of_disjoint_of_mem (s := miss K s')
    (t := hit (interior K) s') ?_ ?_ ?_
  · rw [Set.disjoint_left]
    rintro g hg ⟨x, hx, hgx⟩
    exact lt_asymm hgx (hg x (interior_subset hx))
  · refine (isOpen_miss hK s').mem_nhdsSet.2 fun g hg x hx => ?_
    have hge : s ≤ g x := by
      by_contra h
      exact hg ⟨x, hKO hx, not_le.1 h⟩
    exact hs's.trans_le hge
  · exact (isOpen_hit isOpen_interior s').mem_nhds ⟨q, hqK, hfs'⟩

private theorem disjoint_nhdsSet_compl_miss {K : Set X} (hK : IsCompact K)
    {s : ℝ≥0∞} {f : EpigraphFun X} (hf : f ∈ miss K s) :
    Disjoint (𝓝ˢ (miss K s)ᶜ) (𝓝 f) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [miss]
  obtain ⟨x₀, hx₀K, hmin⟩ :=
    (f.2.lowerSemicontinuousOn K).exists_isMinOn hKne hK
  obtain ⟨s', hss', hs'f⟩ := exists_between (hf x₀ hx₀K)
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK (f.2.isOpen_preimage s')
    (fun x hx => hs'f.trans_le (hmin hx))
  refine Filter.disjoint_of_disjoint_of_mem (s := hit (interior L) s')
    (t := miss L s') ?_ ?_ ?_
  · rw [Set.disjoint_left]
    rintro g ⟨x, hx, hgx⟩ hg
    exact lt_asymm hgx (hg x (interior_subset hx))
  · refine (isOpen_hit isOpen_interior s').mem_nhdsSet.2 fun g hg => ?_
    have hbad : ∃ x ∈ K, g x ≤ s := by
      simpa only [Set.mem_compl_iff, miss, Set.mem_ofPred_eq, not_forall, not_imp, not_lt, exists_prop] using hg
    obtain ⟨x, hxK, hgx⟩ := hbad
    exact ⟨x, hKL hxK, hgx.trans_lt hss'⟩
  · exact (isOpen_miss hL s').mem_nhds fun x hx => hLV hx

instance instRegularSpace : RegularSpace (EpigraphFun X) := by
  refine (regularSpace_generateFrom (show instTopologicalSpace = generateFrom tests from rfl)).2 ?_
  rintro t (⟨⟨⟨O, hO⟩, r⟩, rfl⟩ | ⟨⟨⟨K, hK⟩, r⟩, rfl⟩) f hf
  · exact disjoint_nhdsSet_compl_hit (isOpen_of_mem_countableBasis hO) hf
  · exact disjoint_nhdsSet_compl_miss (spatialCompacts_isCompact hK) hf

/-- Lemma A.4 (p. 100): the countable epigraph topology is metrizable. -/
instance instMetrizableSpace : MetrizableSpace (EpigraphFun X) :=
  metrizableSpace_of_t3_secondCountable (EpigraphFun X)

/-- The lower-semicontinuous envelope of limiting infima over basis sets. -/
def supOfBasis (a : countableBasis X → ℝ≥0∞) : EpigraphFun X :=
  ⟨fun q => ⨆ (U : countableBasis X) (_ : q ∈ (U : Set X)), a U, by
    intro q t ht
    simp only [lt_iSup_iff] at ht
    obtain ⟨U, hqU, htU⟩ := ht
    filter_upwards [(isOpen_of_mem_countableBasis U.2).mem_nhds hqU] with x hx
    exact htU.trans_le (le_iSup₂_of_le U hx le_rfl)⟩

/-- Lemma A.4: every sequence has an epigraph-convergent subsequence. This
adapts the basis-infimum compactness proof from the planar library to X. -/
theorem exists_subseq_tendsto (F : ℕ → EpigraphFun X) :
    ∃ f : EpigraphFun X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 f) := by
  let A : ℕ → countableBasis X → ℝ≥0∞ := fun n U => ⨅ x ∈ (U : Set X), F n x
  obtain ⟨a, -, φ, hφ, hA⟩ := isCompact_univ.tendsto_subseq (x := A) fun n => mem_univ (A n)
  have hAU : ∀ U : countableBasis X, Tendsto (fun n => A (φ n) U) atTop (𝓝 (a U)) :=
    fun U => tendsto_pi_nhds.1 hA U
  refine ⟨supOfBasis a, φ, hφ, ?_⟩
  change Tendsto (F ∘ φ) atTop (@nhds _ (generateFrom tests) (supOfBasis a))
  rw [tendsto_nhds_generateFrom_iff]
  rintro t (⟨⟨⟨U, hU⟩, r⟩, rfl⟩ | ⟨⟨⟨K, hK⟩, r⟩, rfl⟩) hft
  · obtain ⟨q, hqU, hq⟩ := hft
    have haU : a ⟨U, hU⟩ < r :=
      (le_iSup₂_of_le (f := fun (V : countableBasis X) (_ : q ∈ (V : Set X)) => a V)
        ⟨U, hU⟩ hqU le_rfl).trans_lt hq
    filter_upwards [hAU ⟨U, hU⟩ (gt_mem_nhds haU)] with n hn
    change (⨅ x ∈ U, F (φ n) x) < (r : ℝ≥0∞) at hn
    simp only [iInf_lt_iff] at hn
    obtain ⟨x, hxU, hx⟩ := hn
    exact ⟨x, hxU, hx⟩
  · have hcover : K ⊆ ⋃ V : {V : countableBasis X // (r : ℝ≥0∞) < a V}, (V.1 : Set X) := by
      intro x hx
      have h := hft x hx
      change (r : ℝ≥0∞) < ⨆ (U : countableBasis X) (_ : x ∈ (U : Set X)), a U at h
      simp only [lt_iSup_iff] at h
      obtain ⟨V, hxV, hV⟩ := h
      exact mem_iUnion.2 ⟨⟨V, hV⟩, hxV⟩
    obtain ⟨T, hT⟩ := (spatialCompacts_isCompact hK).elim_finite_subcover
      (fun V : {V : countableBasis X // (r : ℝ≥0∞) < a V} => (V.1 : Set X))
      (fun V => isOpen_of_mem_countableBasis V.1.2) hcover
    have hev : ∀ᶠ n in atTop, ∀ V ∈ T, (r : ℝ≥0∞) < A (φ n) V.1 :=
      T.eventually_all.2 fun V _ => hAU V.1 (lt_mem_nhds V.2)
    filter_upwards [hev] with n hn x hx
    obtain ⟨V, hVT, hxV⟩ := mem_iUnion₂.1 (hT hx)
    exact (hn V hVT).trans_le (iInf₂_le x hxV)

instance instSeqCompactSpace : SeqCompactSpace (EpigraphFun X) :=
  ⟨fun F _ => by
    obtain ⟨f, φ, hφ, h⟩ := exists_subseq_tendsto F
    exact ⟨f, mem_univ f, φ, hφ, h⟩⟩

/-- Lemma A.4 (p. 100): the epigraph topology is compact. -/
instance instCompactSpace : CompactSpace (EpigraphFun X) :=
  compactSpace_iff_seqCompactSpace.2 inferInstance

end LocalBase
end EpigraphFun
end PositiveQMetric.Appendix
