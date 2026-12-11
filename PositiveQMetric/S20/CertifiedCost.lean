import PositiveQMetric.S20.Connectors

/-!
# Upper continuity of a sufficient connector cost (SV-20.7)

Lemma 13.39, paper p. 90, text lines 4762–4770. A certificate fixes a mark, two disjoint
open tubes, and the allowed contact windows; its cost is the sum of the two actual
internal endpoint distances in the tubes and the fixed marked arc cost. The certified
cost `F` is the infimum over admissible certificates (SIMPLER: no exact minimum over all
topological replacements is needed).

* `s20_certifiedCost_usc`, `s20_certifiedCost_bddAbove`: if every obstacle of a compact
  fiber has an admissible certificate, and each admissible certificate stays admissible
  with cost at most `cost + ε` near the obstacle (persistence: forbidden-trace clearance
  is open, and the moving window anchor reaches the limiting anchor at vanishing internal
  cost — SV-20.1), then `F` is finite, upper semicontinuous on the fiber and bounded.
* `s20_replacement_of_certificate`: an admissible certificate yields an actual protected
  replacement (as in SV-20.6) of length at most its cost plus any slack.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open LQGMetric.MetricGeometry
open scoped ENNReal
open HigherDimLFPP (Rd)

namespace PositiveQMetric

/-- The certified cost: infimum of the costs of admissible certificates. -/
def s20CertifiedCost {Ob Cert : Type*} (adm : Cert → Ob → Prop) (cost : Cert → Ob → ℝ)
    (o : Ob) : ℝ :=
  ⨅ c : {c : Cert // adm c o}, cost c.1 o

theorem s20_certifiedCost_le {Ob Cert : Type*} {adm : Cert → Ob → Prop}
    {cost : Cert → Ob → ℝ} (hcost0 : ∀ c o, 0 ≤ cost c o) {o : Ob} {c : Cert}
    (hc : adm c o) : s20CertifiedCost adm cost o ≤ cost c o :=
  ciInf_le (⟨0, fun _ ⟨c', hc'⟩ => hc' ▸ hcost0 c'.1 o⟩ :
    BddBelow (range fun c' : {c' : Cert // adm c' o} => cost c'.1 o)) ⟨c, hc⟩

/-- For any slack, some admissible certificate has cost within the slack of `F`. -/
theorem s20_exists_cert_lt {Ob Cert : Type*} {adm : Cert → Ob → Prop}
    {cost : Cert → Ob → ℝ} {o : Ob} (hne : ∃ c, adm c o) {ε : ℝ} (hε : 0 < ε) :
    ∃ c, adm c o ∧ cost c o < s20CertifiedCost adm cost o + ε := by
  have : Nonempty {c : Cert // adm c o} := let ⟨c, hc⟩ := hne; ⟨⟨c, hc⟩⟩
  obtain ⟨⟨c, hc⟩, hlt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right
    (s20CertifiedCost adm cost o) hε)
  exact ⟨c, hc, hlt⟩

/-- SV-20.7: the certified cost is upper semicontinuous on the fiber. -/
theorem s20_certifiedCost_usc {Ob Cert : Type*} [TopologicalSpace Ob] {Fib : Set Ob}
    {adm : Cert → Ob → Prop} {cost : Cert → Ob → ℝ} (hcost0 : ∀ c o, 0 ≤ cost c o)
    (hex : ∀ o ∈ Fib, ∃ c, adm c o)
    (hpersist : ∀ o ∈ Fib, ∀ c, adm c o → ∀ ε > 0,
      ∀ᶠ o' in 𝓝[Fib] o, adm c o' ∧ cost c o' < cost c o + ε) :
    UpperSemicontinuousOn (s20CertifiedCost adm cost) Fib := by
  intro o ho y hy
  obtain ⟨c, hc, hlt⟩ := s20_exists_cert_lt (hex o ho) (sub_pos.mpr hy)
  have hcy : cost c o < y := by rwa [add_sub_cancel] at hlt
  filter_upwards [hpersist o ho c hc (y - cost c o) (by linarith)] with o' ho'
  exact lt_of_le_of_lt (s20_certifiedCost_le hcost0 ho'.1) (by linarith [ho'.2])

/-- Consequently the supremum over a compact fiber is finite. -/
theorem s20_certifiedCost_bddAbove {Ob Cert : Type*} [TopologicalSpace Ob] {Fib : Set Ob}
    (hFib : IsCompact Fib) {adm : Cert → Ob → Prop} {cost : Cert → Ob → ℝ}
    (hcost0 : ∀ c o, 0 ≤ cost c o) (hex : ∀ o ∈ Fib, ∃ c, adm c o)
    (hpersist : ∀ o ∈ Fib, ∀ c, adm c o → ∀ ε > 0,
      ∀ᶠ o' in 𝓝[Fib] o, adm c o' ∧ cost c o' < cost c o + ε) :
    BddAbove (s20CertifiedCost adm cost '' Fib) :=
  (s20_certifiedCost_usc hcost0 hex hpersist).bddAbove_of_isCompact hFib

/-- A normalized simple bridge with a length bound (the length clause of
`s16_normalized_bridge`). -/
theorem s20_normalized_bridge_len {X : Type*} [TopologicalSpace X]
    (E : ExtMetric X) (hEuclidean : Continuous E.val) {P : ℝ → X}
    (hP : E.IsCurve P 0 1) (hfinite : E.len P 0 1 ≠ ∞)
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hstart : P 0 ∈ A) (hend : P 1 ∈ B) :
    ∃ e : S16JoiningArc E, e.curve 0 ∈ A ∧ e.curve 1 ∈ B ∧
      e.carrier ⊆ P '' Icc 0 1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, e.curve t ∉ A ∧ e.curve t ∉ B) ∧
      E.len e.curve 0 1 ≤ E.len P 0 1 := by
  obtain ⟨s, t, L, Q, hs, ht, hst, hL, hQ, hQi, hQ0, hQL,
    hsA, htB, hQr, hQlen, hQavoid⟩ := s16_exists_simple_bridge E hP
      (hEuclidean.comp_continuousOn hP.2) hfinite hA hB hAB hstart hend
  let φ : ℝ → ℝ := fun u => L * u
  have hφc : Continuous φ := continuous_const.mul continuous_id
  have hφmem : MapsTo φ (Icc (0 : ℝ) 1) (Icc 0 L) := fun u hu =>
    ⟨mul_nonneg hL.le hu.1, mul_le_of_le_one_right hL.le hu.2⟩
  let R : ℝ → X := Q ∘ φ
  have hR : E.IsCurve R 0 1 :=
    ⟨zero_le_one, hQ.2.comp hφc.continuousOn hφmem⟩
  have hRi : InjOn R (Icc (0 : ℝ) 1) := by
    intro u hu v hv huv
    exact mul_left_cancel₀ hL.ne' (hQi (hφmem hu) (hφmem hv) huv)
  have hRlen : E.len R 0 1 = E.len Q 0 L := by
    change curveLength ((E.pt ∘ Q) ∘ φ) 0 1 = curveLength (E.pt ∘ Q) 0 L
    simpa only [φ, mul_zero, mul_one] using
      curveLength_comp_of_continuousOn_monotoneOn (E.pt ∘ Q) zero_le_one hφc.continuousOn
        (fun u _ v _ huv => mul_le_mul_of_nonneg_left huv hL.le)
  let e : S16JoiningArc E := ⟨R, hR, hRi, by
    rw [hRlen]
    exact ne_top_of_le_ne_top hfinite hQlen⟩
  refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [e, R, Function.comp_apply, φ, mul_zero, hQ0] using hsA
  · simpa only [e, R, Function.comp_apply, φ, mul_one, hQL] using htB
  · rintro z ⟨u, hu, rfl⟩
    obtain ⟨v, hv, hvR⟩ := hQr (hφmem hu)
    exact ⟨v, ⟨hs.1.trans hv.1, hv.2.trans ht.2⟩, hvR⟩
  · intro u hu
    exact hQavoid (L * u) ⟨mul_pos hL hu.1, mul_lt_of_lt_one_right hL hu.2⟩
  · change E.len R 0 1 ≤ _
    rw [hRlen]
    exact hQlen

/-- Joining two bridges with the intervening marked subarc gives one simple arc, of
length the sum of the three pieces (the assembly step of SV-20.6). -/
theorem s20_join_bridges {X : Type*} {E : ExtMetric X} (m e₁ e₂ : S16JoiningArc E)
    {σm σp : ℝ} (hσm : σm ∈ Icc (0 : ℝ) 1) (hσp : σp ∈ Icc (0 : ℝ) 1) (hσ : σm < σp)
    (he₁0 : e₁.curve 0 = m.curve σm) (he₂0 : e₂.curve 0 = m.curve σp)
    (he₁M : ∀ z ∈ e₁.carrier, z ∈ m.carrier → z = m.curve σm)
    (he₂M : ∀ z ∈ e₂.carrier, z ∈ m.carrier → z = m.curve σp)
    (he₁₂ : Disjoint e₁.carrier e₂.carrier) :
    ∃ R : S16JoiningArc E, R.curve 0 = e₁.curve 1 ∧ R.curve 1 = e₂.curve 1 ∧
      R.carrier = e₁.carrier ∪ (m.curve '' Icc σm σp ∪ e₂.carrier) ∧
      E.len R.curve 0 1 = E.len e₁.curve 0 1 + (E.len m.curve σm σp + E.len e₂.curve 0 1) := by
  let B₁ := e₁.subpath le_rfl le_rfl zero_le_one
  let A₁ : Path (E.pt (e₁.curve 1)) (E.pt (m.curve σm)) :=
    B₁.symm.cast rfl (congrArg E.pt he₁0.symm)
  let A₂ : Path (E.pt (m.curve σm)) (E.pt (m.curve σp)) := m.subpath hσm.1 hσp.2 hσ.le
  let B₃ := e₂.subpath le_rfl le_rfl zero_le_one
  let A₃ : Path (E.pt (m.curve σp)) (E.pt (e₂.curve 1)) :=
    B₃.cast (congrArg E.pt he₂0.symm) rfl
  have hA₁inj : Function.Injective A₁ :=
    (e₁.subpath_injective le_rfl le_rfl zero_lt_one).comp
      unitInterval.symm_involutive.injective
  have hA₂inj : Function.Injective A₂ := m.subpath_injective hσm.1 hσp.2 hσ
  have hA₃inj : Function.Injective A₃ := e₂.subpath_injective le_rfl le_rfl zero_lt_one
  have hA₁r : E.val '' range A₁ = e₁.carrier := by
    change E.val '' range B₁.symm = _
    rw [Path.symm_range]
    exact e₁.subpath_range le_rfl le_rfl zero_le_one
  have hA₂r : E.val '' range A₂ = m.curve '' Icc σm σp := m.subpath_range _ _ _
  have hA₃r : E.val '' range A₃ = e₂.carrier := e₂.subpath_range le_rfl le_rfl zero_le_one
  have hA₂M : m.curve '' Icc σm σp ⊆ m.carrier := image_mono (Icc_subset_Icc hσm.1 hσp.2)
  have hinj₂₃ : Function.Injective (A₂.trans A₃) := by
    apply s16_injective_path_trans A₂ A₃ hA₂inj hA₃inj
    intro s t hst
    have hzM : E.val (A₂ s) ∈ m.carrier :=
      hA₂M (hA₂r ▸ mem_image_of_mem E.val (mem_range_self s))
    have hze : E.val (A₂ s) ∈ e₂.carrier :=
      hst ▸ (hA₃r ▸ mem_image_of_mem E.val (mem_range_self t))
    exact congrArg E.pt (he₂M _ hze hzM)
  have hr₂₃ : E.val '' range (A₂.trans A₃) = m.curve '' Icc σm σp ∪ e₂.carrier := by
    rw [Path.trans_range, image_union, hA₂r, hA₃r]
  have hinj : Function.Injective (A₁.trans (A₂.trans A₃)) := by
    apply s16_injective_path_trans A₁ _ hA₁inj hinj₂₃
    intro s t hst
    have hz1 : E.val (A₁ s) ∈ e₁.carrier := hA₁r ▸ mem_image_of_mem E.val (mem_range_self s)
    have hz : E.val (A₁ s) ∈ m.curve '' Icc σm σp ∪ e₂.carrier :=
      hst ▸ (hr₂₃ ▸ mem_image_of_mem E.val (mem_range_self t))
    rcases hz with hzM | hz2
    · exact congrArg E.pt (he₁M _ hz1 (hA₂M hzM))
    · exact absurd hz2 (disjoint_left.mp he₁₂ hz1)
  have hlen₁ : pathLength A₁ = E.len e₁.curve 0 1 := by
    change pathLength B₁.symm = _
    rw [pathLength_symm, S16JoiningArc.subpath_length]
  have hlen₂ : pathLength A₂ = E.len m.curve σm σp := S16JoiningArc.subpath_length _ _ _ _
  have hlen₃ : pathLength A₃ = E.len e₂.curve 0 1 := by
    change pathLength B₃ = _
    rw [S16JoiningArc.subpath_length]
  have hfin : pathLength (A₁.trans (A₂.trans A₃)) ≠ ∞ := by
    rw [pathLength_trans, pathLength_trans, hlen₁, hlen₂, hlen₃]
    refine ENNReal.add_ne_top.mpr ⟨e₁.finite, ENNReal.add_ne_top.mpr ⟨?_, e₂.finite⟩⟩
    exact ne_top_of_le_ne_top m.finite (curveLength_mono _ hσm.1 hσp.2)
  let R := S16JoiningArc.ofPath (A₁.trans (A₂.trans A₃)) hinj hfin
  refine ⟨R, S16JoiningArc.ofPath_zero _ _ _, S16JoiningArc.ofPath_one _ _ _, ?_, ?_⟩
  · rw [S16JoiningArc.ofPath_carrier, Path.trans_range, image_union, hA₁r, hr₂₃]
  · change pathLength (A₁.trans (A₂.trans A₃)) = _
    rw [pathLength_trans, pathLength_trans, hlen₁, hlen₂, hlen₃]

#print axioms s20_normalized_bridge_len
#print axioms s20_join_bridges

/-- A near-optimal actual path for an internal distance. -/
theorem s20_path_of_internal_lt {X : Type*} (E : ExtMetric X) {T : Set X} {x y : X}
    (hx : x ∈ T) (hy : y ∈ T) {c : ℝ≥0∞} (h : E.internal T (⟨x, hx⟩, ⟨y, hy⟩) < c) :
    ∃ P : Path (E.pt x) (E.pt y), (∀ t, E.val (P t) ∈ T) ∧ pathLength P < c := by
  unfold ExtMetric.internal internalEDist at h
  obtain ⟨⟨P, hPT⟩, hPcost⟩ := iInf_lt_iff.mp h
  refine ⟨P, fun t => ?_, hPcost⟩
  obtain ⟨z, hz, heq⟩ := hPT t
  have hv : z = E.val (P t) := congrArg E.val heq
  exact hv ▸ hz

/-- SV-20.7, replacement from a certificate: two disjoint open tubes avoiding the
forbidden trace outside the respective windows and the protected/opposite marked parts
give an actual simple replacement from the left window to the right window through the
whole protected middle, whose interior misses the whole trace, of length at most the
certified cost. -/
theorem s20_replacement_of_tubes {d : ℕ} (E : ExtMetric (Rd d)) (hEuclidean : Continuous E.val)
    {Ω Tr Wm Wp T₁ T₂ : Set (Rd d)} (hTr : IsClosed Tr) (hWm : Wm ⊆ Tr) (hWp : Wp ⊆ Tr)
    (m : S16JoiningArc E) {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hmΩ : m.carrier ⊆ Ω) (hmiss : Disjoint m.carrier Tr)
    (hT₁Ω : T₁ ⊆ Ω) (hT₂Ω : T₂ ⊆ Ω) (hT₁₂ : Disjoint T₁ T₂)
    (hT₁F : Disjoint T₁ (Tr \ Wm)) (hT₂F : Disjoint T₂ (Tr \ Wp))
    (hT₁m : Disjoint T₁ (m.curve '' Icc u 1)) (hT₂m : Disjoint T₂ (m.curve '' Icc 0 v))
    {am ap : Rd d} (ham : am ∈ T₁) (hap : ap ∈ T₂) (hamW : am ∈ Wm) (hapW : ap ∈ Wp)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ∈ Icc (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Icc (0 : ℝ) 1)
    (h1 : m.curve σ₁ ∈ T₁) (h2 : m.curve σ₂ ∈ T₂) {c₁ c₂ : ℝ≥0∞}
    (hc₁ : E.internal T₁ (⟨am, ham⟩, ⟨m.curve σ₁, h1⟩) < c₁)
    (hc₂ : E.internal T₂ (⟨m.curve σ₂, h2⟩, ⟨ap, hap⟩) < c₂) :
    ∃ R : S16JoiningArc E, ∃ zm ∈ Wm, ∃ zp ∈ Wp, R.curve 0 = zm ∧ R.curve 1 = zp ∧
      R.carrier ⊆ Ω ∧ (∀ t ∈ Ioo (0 : ℝ) 1, R.curve t ∉ Tr) ∧
      m.curve '' Icc u v ⊆ R.carrier ∧ E.len R.curve 0 1 ≤ c₁ + E.len m.curve 0 1 + c₂ := by
  have hMcl : IsClosed m.carrier := (m.isCompact hEuclidean).isClosed
  obtain ⟨P₁, hP₁T, hP₁len⟩ := s20_path_of_internal_lt E ham h1 hc₁
  obtain ⟨P₂, hP₂T, hP₂len⟩ := s20_path_of_internal_lt E h2 hap hc₂
  -- the left bridge along the reversed path
  let Q₁ : ℝ → Rd d := fun t => E.val (P₁.extend (0 + 1 - t))
  have hQ₁ : E.IsCurve Q₁ 0 1 := ⟨zero_le_one, (P₁.continuous_extend.comp
    (continuous_const.sub continuous_id)).continuousOn⟩
  have hQ₁len : E.len Q₁ 0 1 = pathLength P₁ := by
    change E.len (fun t => (E.val ∘ P₁.extend) (0 + 1 - t)) 0 1 = _
    rw [E.len_reverse (E.val ∘ P₁.extend) zero_le_one]
    rfl
  have hQ₁0 : Q₁ 0 = m.curve σ₁ := by simp [Q₁]
  have hQ₁1 : Q₁ 1 = am := by simp [Q₁]
  have hQ₁T : ∀ t, Q₁ t ∈ T₁ := fun t => hP₁T _
  obtain ⟨e₁, he₁0, he₁1, he₁car, he₁miss, he₁len⟩ := s20_normalized_bridge_len E hEuclidean hQ₁
    (hQ₁len ▸ ne_top_of_lt hP₁len) hMcl hTr hmiss (hQ₁0 ▸ ⟨σ₁, hσ₁, rfl⟩) (hQ₁1 ▸ hWm hamW)
  -- the right bridge
  let Q₂ : ℝ → Rd d := fun t => E.val (P₂.extend t)
  have hQ₂ : E.IsCurve Q₂ 0 1 := ⟨zero_le_one, P₂.continuous_extend.continuousOn⟩
  have hQ₂len : E.len Q₂ 0 1 = pathLength P₂ := rfl
  have hQ₂0 : Q₂ 0 = m.curve σ₂ := by simp [Q₂]
  have hQ₂1 : Q₂ 1 = ap := by simp [Q₂]
  have hQ₂T : ∀ t, Q₂ t ∈ T₂ := fun t => hP₂T _
  obtain ⟨e₂, he₂0, he₂1, he₂car, he₂miss, he₂len⟩ := s20_normalized_bridge_len E hEuclidean hQ₂
    (hQ₂len ▸ ne_top_of_lt hP₂len) hMcl hTr hmiss (hQ₂0 ▸ ⟨σ₂, hσ₂, rfl⟩) (hQ₂1 ▸ hWp hapW)
  have he₁T : e₁.carrier ⊆ T₁ := fun z hz => by
    obtain ⟨t, -, rfl⟩ := he₁car hz
    exact hQ₁T t
  have he₂T : e₂.carrier ⊆ T₂ := fun z hz => by
    obtain ⟨t, -, rfl⟩ := he₂car hz
    exact hQ₂T t
  have he₁0T := he₁T ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have he₁1T := he₁T ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have he₂0T := he₂T ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have he₂1T := he₂T ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨σm, hσm, hσmeq⟩ := he₁0
  obtain ⟨σp, hσp, hσpeq⟩ := he₂0
  have hσmu : σm < u := by
    by_contra hn
    exact disjoint_left.mp hT₁m he₁0T ⟨σm, ⟨le_of_not_gt hn, hσm.2⟩, hσmeq⟩
  have hvσp : v < σp := by
    by_contra hn
    exact disjoint_left.mp hT₂m he₂0T ⟨σp, ⟨hσp.1, le_of_not_gt hn⟩, hσpeq⟩
  have he₁W : e₁.curve 1 ∈ Wm := by
    by_contra hn
    exact disjoint_left.mp hT₁F he₁1T ⟨he₁1, hn⟩
  have he₂W : e₂.curve 1 ∈ Wp := by
    by_contra hn
    exact disjoint_left.mp hT₂F he₂1T ⟨he₂1, hn⟩
  have hnotTr : ∀ {z}, z ∈ m.carrier → z ∉ Tr := fun hz hzT => disjoint_left.mp hmiss hz hzT
  have hcontact : ∀ (e : S16JoiningArc E), (∀ t ∈ Ioo (0 : ℝ) 1, e.curve t ∉ m.carrier ∧
      e.curve t ∉ Tr) → e.curve 1 ∈ Tr → ∀ z ∈ e.carrier, z ∈ m.carrier → z = e.curve 0 := by
    rintro e hmiss' h1 z ⟨t, ht, rfl⟩ hzM
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]
    rcases eq_or_lt_of_le ht.2 with h1' | h1'
    · rw [h1'] at hzM; exact absurd h1 (hnotTr hzM)
    · exact absurd hzM (hmiss' t ⟨h0, h1'⟩).1
  have hcontactTr : ∀ (e : S16JoiningArc E), (∀ t ∈ Ioo (0 : ℝ) 1, e.curve t ∉ m.carrier ∧
      e.curve t ∉ Tr) → e.curve 0 ∈ m.carrier → ∀ z ∈ e.carrier, z ∈ Tr → z = e.curve 1 := by
    rintro e hmiss' h0 z ⟨t, ht, rfl⟩ hzT
    rcases eq_or_lt_of_le ht.1 with h0' | h0'
    · rw [← h0'] at hzT; exact absurd hzT (hnotTr h0)
    rcases eq_or_lt_of_le ht.2 with h1' | h1'
    · rw [h1']
    · exact absurd hzT (hmiss' t ⟨h0', h1'⟩).2
  obtain ⟨R, hR0, hR1, hRcar, hRlen⟩ := s20_join_bridges m e₁ e₂ hσm hσp (by linarith)
    hσmeq.symm hσpeq.symm
    (fun z hz hzM => (hcontact e₁ he₁miss he₁1 z hz hzM).trans hσmeq.symm)
    (fun z hz hzM => (hcontact e₂ he₂miss he₂1 z hz hzM).trans hσpeq.symm)
    (disjoint_left.mpr fun z h1 h2 => disjoint_left.mp hT₁₂ (he₁T h1) (he₂T h2))
  have hRTr : ∀ z ∈ R.carrier, z ∈ Tr → z = R.curve 0 ∨ z = R.curve 1 := by
    intro z hz hzT
    rw [hRcar] at hz
    rcases hz with hz1 | hzM | hz2
    · exact Or.inl (hR0 ▸ hcontactTr e₁ he₁miss (hσmeq ▸ ⟨σm, hσm, rfl⟩) z hz1 hzT)
    · exact absurd hzT (hnotTr (image_mono (Icc_subset_Icc hσm.1 hσp.2) hzM))
    · exact Or.inr (hR1 ▸ hcontactTr e₂ he₂miss (hσpeq ▸ ⟨σp, hσp, rfl⟩) z hz2 hzT)
  refine ⟨R, e₁.curve 1, he₁W, e₂.curve 1, he₂W, hR0, hR1, ?_, ?_, ?_, ?_⟩
  · rw [hRcar]
    rintro z (hz | hz | hz)
    · exact hT₁Ω (he₁T hz)
    · exact hmΩ (image_mono (Icc_subset_Icc hσm.1 hσp.2) hz)
    · exact hT₂Ω (he₂T hz)
  · intro t ht hzT
    have hz : R.curve t ∈ R.carrier := ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    rcases hRTr _ hz hzT with h0 | h1
    · have := R.injective (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ h0
      linarith [ht.1]
    · have := R.injective (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ h1
      linarith [ht.2]
  · intro z hz
    rw [hRcar]
    exact Or.inr (Or.inl (image_mono (Icc_subset_Icc (by linarith) (by linarith)) hz))
  · rw [hRlen]
    calc E.len e₁.curve 0 1 + (E.len m.curve σm σp + E.len e₂.curve 0 1)
        ≤ E.len Q₁ 0 1 + (E.len m.curve 0 1 + E.len Q₂ 0 1) :=
          add_le_add he₁len (add_le_add (curveLength_mono _ hσm.1 hσp.2) he₂len)
      _ ≤ c₁ + (E.len m.curve 0 1 + c₂) := by
          rw [hQ₁len, hQ₂len]
          exact add_le_add hP₁len.le (add_le_add le_rfl hP₂len.le)
      _ = c₁ + E.len m.curve 0 1 + c₂ := (add_assoc _ _ _).symm

#print axioms s20_replacement_of_tubes

/-- A thin thickening of a compact set stays in an open neighbourhood and keeps a
uniform clearance from a disjoint closed set. -/
theorem s20_thickening_clear {X : Type*} [MetricSpace X] {S O F : Set X} (hS : IsCompact S)
    (hO : IsOpen O) (hSO : S ⊆ O) (hF : IsClosed F) (hSF : Disjoint S F) :
    ∃ δ > 0, Metric.thickening δ S ⊆ O ∧
      ∀ x ∈ Metric.thickening δ S, ∀ y ∈ F, δ ≤ dist x y := by
  obtain ⟨r₁, hr₁, hsub⟩ := hS.exists_thickening_subset_open hO hSO
  obtain ⟨r₂, hr₂, hsep⟩ := Metric.exists_pos_forall_lt_edist hS hF hSF
  have hr₂' : (0 : ℝ) < r₂ := by exact_mod_cast hr₂
  refine ⟨min r₁ ((r₂ : ℝ) / 2), lt_min hr₁ (by positivity),
    (Metric.thickening_mono (min_le_left _ _) S).trans hsub, ?_⟩
  intro x hx y hy
  obtain ⟨x', hx', hxx'⟩ := Metric.mem_thickening_iff.mp hx
  have h := hsep x' hx' y hy
  rw [edist_dist] at h
  have h' : (r₂ : ℝ) < dist x' y := by
    have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r₂.2).mp
      (by simpa [ENNReal.ofReal_coe_nnreal] using h)
    exact this
  have htri := dist_triangle x' x y
  rw [dist_comm x' x] at htri
  have : min r₁ ((r₂ : ℝ) / 2) ≤ (r₂ : ℝ) / 2 := min_le_right _ _
  linarith

/-- SV-20.7, every obstacle has an admissible certificate: SV-20.6's B.8 construction,
with the left simple connector forbidden to the right route, yields two disjoint open
tubes with positive clearance from the forbidden trace portions, avoiding the protected
and opposite marked portions, carrying finite internal connections. -/
theorem s20_exists_certificate_tubes {d : ℕ} (hd : 3 ≤ d)
    (E : ExtMetric (Rd d)) (hEuclidean : Continuous E.val)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    {Ω : Set (Rd d)} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    {Z : Set (Rd d)} (hZ : Appendix.IsEmbeddedIntervalSubset Z)
    {Tr Wm Wp : Set (Rd d)} (hTr : IsClosed Tr) (hTrZ : Tr ∩ Ω ⊆ Z) (hWm : Wm ⊆ Tr)
    (hWp : Wp ⊆ Tr) (hFm : IsClosed (Tr \ Wm)) (hFp : IsClosed (Tr \ Wp))
    (hWmWp : Disjoint Wm Wp) {am ap : Rd d} (ham : am ∈ Wm) (hap : ap ∈ Wp)
    (hamΩ : am ∈ Ω) (hapΩ : ap ∈ Ω) (hnsm : E.Nonsingular am) (hnsp : E.Nonsingular ap)
    (m : S16JoiningArc E) {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hmΩ : m.carrier ⊆ Ω) (hmiss : Disjoint m.carrier Tr) :
    ∃ T₁ T₂ : Set (Rd d), IsOpen T₁ ∧ IsOpen T₂ ∧ T₁ ⊆ Ω ∧ T₂ ⊆ Ω ∧ Disjoint T₁ T₂ ∧
      (∃ δ > 0, ∀ x ∈ T₁, ∀ y ∈ Tr \ Wm, δ ≤ dist x y) ∧
      (∃ δ > 0, ∀ x ∈ T₂, ∀ y ∈ Tr \ Wp, δ ≤ dist x y) ∧
      Disjoint T₁ (m.curve '' Icc u 1) ∧ Disjoint T₂ (m.curve '' Icc 0 v) ∧
      ∃ (h₁ : am ∈ T₁) (h₂ : ap ∈ T₂) (h₃ : m.curve 0 ∈ T₁) (h₄ : m.curve 1 ∈ T₂),
        E.internal T₁ (⟨am, h₁⟩, ⟨m.curve 0, h₃⟩) < ∞ ∧
        E.internal T₂ (⟨m.curve 1, h₄⟩, ⟨ap, h₂⟩) < ∞ := by
  classical
  have hZm : Appendix.IsEmbeddedIntervalSubset m.carrier := by
    simpa [S16JoiningArc.carrier] using m.intervalObstacle hEuclidean le_rfl le_rfl
  have hm0 : m.curve 0 ∈ m.carrier := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hm1 : m.curve 1 ∈ m.carrier := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hnotTr : ∀ {z}, z ∈ m.carrier → z ∉ Tr := fun hz hzT => disjoint_left.mp hmiss hz hzT
  have hmuc : IsCompact (m.curve '' Icc u 1) := isCompact_Icc.image_of_continuousOn
    ((hEuclidean.comp_continuousOn m.isCurve.2).mono (Icc_subset_Icc hu.le le_rfl))
  have hm0vc : IsCompact (m.curve '' Icc 0 v) := isCompact_Icc.image_of_continuousOn
    ((hEuclidean.comp_continuousOn m.isCurve.2).mono (Icc_subset_Icc le_rfl hv.le))
  -- the left route
  set FL := (Tr \ Wm) ∪ m.curve '' Icc u 1 with hFLdef
  have hFLcl : IsClosed FL := hFm.union hmuc.isClosed
  have hFLZ : FL ∩ Ω ⊆ ⋃ i, (![Z, m.carrier, ∅] : Fin 3 → Set (Rd d)) i := by
    rintro z ⟨hz | hz, hzΩ⟩
    · exact mem_iUnion.mpr ⟨0, hTrZ ⟨hz.1, hzΩ⟩⟩
    · obtain ⟨t, ht, rfl⟩ := hz
      exact mem_iUnion.mpr ⟨1, ⟨t, ⟨hu.le.trans ht.1, ht.2⟩, rfl⟩⟩
  have hamFL : am ∉ FL := by
    rintro (h | ⟨σ, hσ, hσeq⟩)
    · exact h.2 ham
    · exact hnotTr (hσeq ▸ ⟨σ, ⟨hu.le.trans hσ.1, hσ.2⟩, rfl⟩) (hWm ham)
  have hm0FL : m.curve 0 ∉ FL := by
    rintro (h | ⟨σ, hσ, hσeq⟩)
    · exact hnotTr hm0 h.1
    · have := m.injective ⟨hu.le.trans hσ.1, hσ.2⟩ ⟨le_rfl, zero_le_one⟩ hσeq
      linarith [hσ.1]
  have hK : FL ∩ Ω ⊆ (⋃ i ∈ (Finset.univ : Finset (Fin 3)),
      (![Z, m.carrier, ∅] : Fin 3 → Set (Rd d)) i) ∩ Ω := fun z hz => by
    refine ⟨?_, hz.2⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hFLZ hz)
    exact mem_biUnion (Finset.mem_univ i) hi
  obtain ⟨hGo, hGc⟩ := intervalObstacle_complement_connected hd hΩ hΩc Finset.univ
    (![Z, m.carrier, ∅]) (fun i _ => by fin_cases i <;> simp [hZ, hZm,
      s20_isEmbeddedIntervalSubset_empty]) hK
    (by
      have : ((↑) ⁻¹' (FL ∩ Ω) : Set ↥(Ω ∩ ⋃ i ∈ (Finset.univ : Finset (Fin 3)),
          (![Z, m.carrier, ∅] : Fin 3 → Set (Rd d)) i)) = (↑) ⁻¹' FL := by
        ext z; exact ⟨fun h => h.1, fun h => ⟨h, z.2.1⟩⟩
      rw [this]; exact hFLcl.preimage continuous_subtype_val)
  have hGeq : Ω \ (FL ∩ Ω) = Ω \ FL := by
    ext z
    simp only [Set.mem_sdiff, mem_inter_iff, not_and]
    exact ⟨fun h => ⟨h.1, fun hz => h.2 hz h.1⟩, fun h => ⟨h.1, fun hz _ => h.2 hz⟩⟩
  rw [hGeq] at hGo hGc
  obtain ⟨P, hPG, hPfin⟩ := s16_nonsingular_rectifiable_connected E hbox hdense hGo hGc
    ⟨am, hamΩ, hamFL⟩ ⟨m.curve 0, hmΩ hm0, hm0FL⟩ hnsm (m.nonsingular ⟨le_rfl, zero_le_one⟩)
  have hne : am ≠ m.curve 0 := fun h => hnotTr hm0 (h ▸ hWm ham)
  obtain ⟨ℓ, Q, hℓ, hQ, hQmaps, hQ0, hQℓ, hQinj, hQlen⟩ :=
    E.s16_exists_simple_connector hne P hPfin
  set SL := Q '' Icc 0 ℓ with hSL
  have hSLc : IsCompact SL := isCompact_Icc.image_of_continuousOn
    (hEuclidean.comp_continuousOn hQ.2)
  have hSLG : SL ⊆ Ω \ FL := by
    rintro z ⟨t, ht, rfl⟩
    obtain ⟨w, ⟨s, rfl⟩, hw⟩ := hQmaps ht
    exact hw ▸ hPG s
  have hZSL : Appendix.IsEmbeddedIntervalSubset SL :=
    s20_isEmbeddedIntervalSubset_image isCompact_Icc (hEuclidean.comp_continuousOn hQ.2) hQinj
  -- the right route forbids the whole left simple connector
  set FR := (Tr \ Wp) ∪ m.curve '' Icc 0 v ∪ SL with hFRdef
  have hFRcl : IsClosed FR := (hFp.union hm0vc.isClosed).union hSLc.isClosed
  have hFRZ : FR ∩ Ω ⊆ ⋃ i, (![Z, m.carrier, SL] : Fin 3 → Set (Rd d)) i := by
    rintro z ⟨(hz | hz) | hz, hzΩ⟩
    · exact mem_iUnion.mpr ⟨0, hTrZ ⟨hz.1, hzΩ⟩⟩
    · obtain ⟨t, ht, rfl⟩ := hz
      exact mem_iUnion.mpr ⟨1, ⟨t, ⟨ht.1, ht.2.trans hv.le⟩, rfl⟩⟩
    · exact mem_iUnion.mpr ⟨2, hz⟩
  have hapFR : ap ∉ FR := by
    rintro ((h | ⟨σ, hσ, hσeq⟩) | h)
    · exact h.2 hap
    · exact hnotTr (hσeq ▸ ⟨σ, ⟨hσ.1, hσ.2.trans hv.le⟩, rfl⟩) (hWp hap)
    · exact (hSLG h).2 (Or.inl ⟨hWp hap, fun h' => disjoint_left.mp hWmWp h' hap⟩)
  have hm1FR : m.curve 1 ∉ FR := by
    rintro ((h | ⟨σ, hσ, hσeq⟩) | h)
    · exact hnotTr hm1 h.1
    · have := m.injective ⟨hσ.1, hσ.2.trans hv.le⟩ ⟨zero_le_one, le_rfl⟩ hσeq
      linarith [hσ.2]
    · exact (hSLG h).2 (Or.inr ⟨1, ⟨by linarith, le_rfl⟩, rfl⟩)
  have hK' : FR ∩ Ω ⊆ (⋃ i ∈ (Finset.univ : Finset (Fin 3)),
      (![Z, m.carrier, SL] : Fin 3 → Set (Rd d)) i) ∩ Ω := fun z hz => by
    refine ⟨?_, hz.2⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hFRZ hz)
    exact mem_biUnion (Finset.mem_univ i) hi
  obtain ⟨hGo', hGc'⟩ := intervalObstacle_complement_connected hd hΩ hΩc Finset.univ
    (![Z, m.carrier, SL]) (fun i _ => by fin_cases i <;> simp [hZ, hZm, hZSL]) hK'
    (by
      have : ((↑) ⁻¹' (FR ∩ Ω) : Set ↥(Ω ∩ ⋃ i ∈ (Finset.univ : Finset (Fin 3)),
          (![Z, m.carrier, SL] : Fin 3 → Set (Rd d)) i)) = (↑) ⁻¹' FR := by
        ext z; exact ⟨fun h => h.1, fun h => ⟨h, z.2.1⟩⟩
      rw [this]; exact hFRcl.preimage continuous_subtype_val)
  have hGeq' : Ω \ (FR ∩ Ω) = Ω \ FR := by
    ext z
    simp only [Set.mem_sdiff, mem_inter_iff, not_and]
    exact ⟨fun h => ⟨h.1, fun hz => h.2 hz h.1⟩, fun h => ⟨h.1, fun hz _ => h.2 hz⟩⟩
  rw [hGeq'] at hGo' hGc'
  obtain ⟨P', hP'G, hP'fin⟩ := s16_nonsingular_rectifiable_connected E hbox hdense hGo' hGc'
    ⟨m.curve 1, hmΩ hm1, hm1FR⟩ ⟨ap, hapΩ, hapFR⟩ (m.nonsingular ⟨zero_le_one, le_rfl⟩) hnsp
  set SR := E.val '' range P' with hSR
  have hSRc : IsCompact SR := (isCompact_range P'.continuous).image (hEuclidean)
  have hSRG : SR ⊆ Ω \ FR := by
    rintro z ⟨w, ⟨s, rfl⟩, rfl⟩
    exact hP'G s
  -- the two tubes
  have hSLΩ : SL ⊆ Ω := fun z hz => (hSLG hz).1
  have hSRΩ : SR ⊆ Ω := fun z hz => (hSRG hz).1
  have hdLR : Disjoint SL SR := disjoint_left.mpr fun z hzL hzR => (hSRG hzR).2 (Or.inr hzL)
  obtain ⟨δ₁, hδ₁, hT₁Ω, hT₁clear⟩ := s20_thickening_clear hSLc hΩ hSLΩ
    (hFLcl.union hSRc.isClosed) (disjoint_left.mpr fun z hzL hz => by
      rcases hz with hz | hz
      · exact (hSLG hzL).2 hz
      · exact disjoint_left.mp hdLR hzL hz)
  obtain ⟨δ₂, hδ₂, hT₂Ω, hT₂clear⟩ := s20_thickening_clear hSRc hΩ hSRΩ
    (hFRcl.union hSLc.isClosed) (disjoint_left.mpr fun z hzR hz => by
      rcases hz with hz | hz
      · exact (hSRG hzR).2 hz
      · exact disjoint_left.mp hdLR hz hzR)
  set δ := min δ₁ δ₂ / 2 with hδ
  have hδpos : 0 < δ := by have := lt_min hδ₁ hδ₂; positivity
  have hδ₁' : δ ≤ δ₁ := by have := min_le_left δ₁ δ₂; linarith
  have hδ₂' : δ ≤ δ₂ := by have := min_le_right δ₁ δ₂; linarith
  set T₁ := Metric.thickening δ SL
  set T₂ := Metric.thickening δ SR
  have hT₁sub : T₁ ⊆ Metric.thickening δ₁ SL := Metric.thickening_mono hδ₁' SL
  have hT₂sub : T₂ ⊆ Metric.thickening δ₂ SR := Metric.thickening_mono hδ₂' SR
  have hSLT : SL ⊆ T₁ := Metric.self_subset_thickening hδpos SL
  have hSRT : SR ⊆ T₂ := Metric.self_subset_thickening hδpos SR
  have hamSL : am ∈ SL := ⟨0, ⟨le_rfl, hℓ.le⟩, hQ0⟩
  have hm0SL : m.curve 0 ∈ SL := ⟨ℓ, ⟨hℓ.le, le_rfl⟩, hQℓ⟩
  have hm1SR : m.curve 1 ∈ SR := ⟨P' 0, mem_range_self _, by simp⟩
  have hapSR : ap ∈ SR := ⟨P' 1, mem_range_self _, by simp⟩
  refine ⟨T₁, T₂, Metric.isOpen_thickening, Metric.isOpen_thickening, hT₁sub.trans hT₁Ω,
    hT₂sub.trans hT₂Ω, ?_, ⟨δ₁, hδ₁, fun x hx y hy => hT₁clear x (hT₁sub hx) y
      (Or.inl (Or.inl hy))⟩, ⟨δ₂, hδ₂, fun x hx y hy => hT₂clear x (hT₂sub hx) y
      (Or.inl (Or.inl (Or.inl hy)))⟩, ?_, ?_, hSLT hamSL, hSRT hapSR, hSLT hm0SL, hSRT hm1SR, ?_, ?_⟩
  · rw [disjoint_left]
    intro z hz1 hz2
    obtain ⟨x, hx, hzx⟩ := Metric.mem_thickening_iff.mp hz1
    obtain ⟨y, hy, hzy⟩ := Metric.mem_thickening_iff.mp hz2
    have := hT₁clear x (Metric.self_subset_thickening hδ₁ SL hx) y (Or.inr hy)
    have htri := dist_triangle x z y
    rw [dist_comm x z] at htri
    have := min_le_left δ₁ δ₂
    linarith
  · rw [disjoint_left]
    intro z hz hzm
    exact (lt_irrefl _ (lt_of_le_of_lt (hT₁clear z (hT₁sub hz) z (Or.inl (Or.inr hzm)))
      (by rw [dist_self]; exact hδ₁))).elim
  · rw [disjoint_left]
    intro z hz hzm
    exact (lt_irrefl _ (lt_of_le_of_lt (hT₂clear z (hT₂sub hz) z (Or.inl (Or.inl (Or.inr hzm))))
      (by rw [dist_self]; exact hδ₂))).elim
  · -- the left simple connector lies in `T₁`
    have hQT : MapsTo Q (Icc 0 ℓ) T₁ := fun t ht => hSLT ⟨t, ht, rfl⟩
    have := E.internal_le_len T₁ hQ hQT
    simp only [hQ0, hQℓ] at this
    refine lt_of_le_of_lt this ?_
    exact lt_of_le_of_lt hQlen (lt_top_iff_ne_top.mpr hPfin)
  · have hPT : ∀ t, E.val (P' t) ∈ T₂ := fun t => hSRT ⟨P' t, mem_range_self _, rfl⟩
    unfold ExtMetric.internal
    refine lt_of_le_of_lt (internalEDist_le_pathLength P' (fun t => ⟨E.val (P' t), hPT t,
      rfl⟩)) (lt_top_iff_ne_top.mpr hP'fin)

#print axioms s20_thickening_clear
#print axioms s20_exists_certificate_tubes

end PositiveQMetric

namespace PositiveQMetric

/-- A family of window obstacles over a fiber (SV-20.3): the relevant old trace in the
routing buffer, the two open windows and their anchors, with the persistence properties
of the code topology: forbidden traces are upper semicontinuous, and moving anchors reach
the limiting anchor at vanishing internal cost (SV-20.1, `window_anchor_converges`). -/
structure S20ObstacleFamily {d : ℕ} (E : ExtMetric (Rd d)) (Ω : Set (Rd d)) (Ob : Type*)
    [TopologicalSpace Ob] (Fib : Set Ob) where
  Tr : Ob → Set (Rd d)
  Wm : Ob → Set (Rd d)
  Wp : Ob → Set (Rd d)
  am : Ob → Rd d
  ap : Ob → Rd d
  Z : Ob → Set (Rd d)
  hTr : ∀ o ∈ Fib, IsClosed (Tr o)
  hZ : ∀ o ∈ Fib, Appendix.IsEmbeddedIntervalSubset (Z o)
  hTrZ : ∀ o ∈ Fib, Tr o ∩ Ω ⊆ Z o
  hWm : ∀ o ∈ Fib, Wm o ⊆ Tr o
  hWp : ∀ o ∈ Fib, Wp o ⊆ Tr o
  hFm : ∀ o ∈ Fib, IsClosed (Tr o \ Wm o)
  hFp : ∀ o ∈ Fib, IsClosed (Tr o \ Wp o)
  hWmWp : ∀ o ∈ Fib, Disjoint (Wm o) (Wp o)
  ham : ∀ o ∈ Fib, am o ∈ Wm o
  hap : ∀ o ∈ Fib, ap o ∈ Wp o
  hamΩ : ∀ o ∈ Fib, am o ∈ Ω
  hapΩ : ∀ o ∈ Fib, ap o ∈ Ω
  hnsm : ∀ o ∈ Fib, E.Nonsingular (am o)
  hnsp : ∀ o ∈ Fib, E.Nonsingular (ap o)
  margin : ℝ
  margin_pos : 0 < margin
  trace_usc : ∀ o ∈ Fib, ∀ δ > 0, ∀ᶠ o' in 𝓝[Fib] o, ∀ x ∈ Tr o',
    (∃ y ∈ Tr o, dist x y < δ) ∨ ∀ z ∈ Ω, margin ≤ dist x z
  forbm_usc : ∀ o ∈ Fib, ∀ δ > 0, ∀ᶠ o' in 𝓝[Fib] o,
    ∀ x ∈ Tr o' \ Wm o', (∃ y ∈ Tr o \ Wm o, dist x y < δ) ∨ ∀ z ∈ Ω, margin ≤ dist x z
  forbp_usc : ∀ o ∈ Fib, ∀ δ > 0, ∀ᶠ o' in 𝓝[Fib] o,
    ∀ x ∈ Tr o' \ Wp o', (∃ y ∈ Tr o \ Wp o, dist x y < δ) ∨ ∀ z ∈ Ω, margin ≤ dist x z
  anchor_m : ∀ o ∈ Fib, ∀ T : Set (Rd d), IsOpen T → ∀ h : am o ∈ T, ∀ ε > 0,
    ∀ᶠ o' in 𝓝[Fib] o, ∃ h' : am o' ∈ T, E.internal T (⟨am o', h'⟩, ⟨am o, h⟩) <
      ENNReal.ofReal ε
  anchor_p : ∀ o ∈ Fib, ∀ T : Set (Rd d), IsOpen T → ∀ h : ap o ∈ T, ∀ ε > 0,
    ∀ᶠ o' in 𝓝[Fib] o, ∃ h' : ap o' ∈ T, E.internal T (⟨ap o, h⟩, ⟨ap o', h'⟩) <
      ENNReal.ofReal ε

/-- A finite catalog of marks (SV-20.4–SV-20.5): every obstacle of the fiber misses some
mark with positive clearance. -/
structure S20MarkCatalog {d : ℕ} (E : ExtMetric (Rd d)) (Ω : Set (Rd d)) (Ob : Type*)
    (Fib : Set Ob) (Tr : Ob → Set (Rd d)) where
  ι : Type
  fin : Fintype ι
  m : ι → S16JoiningArc E
  u : ι → ℝ
  v : ι → ℝ
  hu : ∀ j, 0 < u j
  huv : ∀ j, u j < v j
  hv : ∀ j, v j < 1
  hmΩ : ∀ j, (m j).carrier ⊆ Ω
  missed : ∀ o ∈ Fib, ∃ j, ∃ δ > 0, ∀ x ∈ (m j).carrier, ∀ y ∈ Tr o, δ ≤ dist x y

namespace S20ObstacleFamily

variable {d : ℕ} {E : ExtMetric (Rd d)} {Ω : Set (Rd d)} {Ob : Type*} [TopologicalSpace Ob]
  {Fib : Set Ob} (F : S20ObstacleFamily E Ω Ob Fib) (Mk : S20MarkCatalog E Ω Ob Fib F.Tr)

/-- The tube certificates (mark, left tube, right tube). -/
abbrev Cert := Mk.ι × Set (Rd d) × Set (Rd d)

/-- Admissibility of a certificate at an obstacle, with explicit positive clearances. -/
def Adm (c : F.Cert Mk) (o : Ob) : Prop :=
  IsOpen c.2.1 ∧ IsOpen c.2.2 ∧ c.2.1 ⊆ Ω ∧ c.2.2 ⊆ Ω ∧ Disjoint c.2.1 c.2.2 ∧
    Disjoint c.2.1 ((Mk.m c.1).curve '' Icc (Mk.u c.1) 1) ∧
    Disjoint c.2.2 ((Mk.m c.1).curve '' Icc 0 (Mk.v c.1)) ∧
    (∃ δ > 0, ∀ x ∈ c.2.1, ∀ y ∈ F.Tr o \ F.Wm o, δ ≤ dist x y) ∧
    (∃ δ > 0, ∀ x ∈ c.2.2, ∀ y ∈ F.Tr o \ F.Wp o, δ ≤ dist x y) ∧
    (∃ δ > 0, ∀ x ∈ (Mk.m c.1).carrier, ∀ y ∈ F.Tr o, δ ≤ dist x y) ∧
    ∃ (h₁ : F.am o ∈ c.2.1) (h₂ : F.ap o ∈ c.2.2) (h₃ : (Mk.m c.1).curve 0 ∈ c.2.1)
      (h₄ : (Mk.m c.1).curve 1 ∈ c.2.2),
      E.internal c.2.1 (⟨F.am o, h₁⟩, ⟨(Mk.m c.1).curve 0, h₃⟩) < ∞ ∧
      E.internal c.2.2 (⟨(Mk.m c.1).curve 1, h₄⟩, ⟨F.ap o, h₂⟩) < ∞

open Classical in
/-- The cost of a certificate: two actual internal endpoint distances and the mark length. -/
def cost (c : F.Cert Mk) (o : Ob) : ℝ :=
  if h : F.am o ∈ c.2.1 ∧ F.ap o ∈ c.2.2 ∧ (Mk.m c.1).curve 0 ∈ c.2.1 ∧
      (Mk.m c.1).curve 1 ∈ c.2.2 then
    (E.internal c.2.1 (⟨F.am o, h.1⟩, ⟨(Mk.m c.1).curve 0, h.2.2.1⟩)).toReal +
      (E.len (Mk.m c.1).curve 0 1).toReal +
      (E.internal c.2.2 (⟨(Mk.m c.1).curve 1, h.2.2.2⟩, ⟨F.ap o, h.2.1⟩)).toReal
  else 0

theorem cost_nonneg (c : F.Cert Mk) (o : Ob) : 0 ≤ F.cost Mk c o := by
  unfold cost
  split_ifs <;> positivity

/-- The certified detour cost `F_E`. -/
def certifiedCost (o : Ob) : ℝ := s20CertifiedCost (F.Adm Mk) (F.cost Mk) o

theorem exists_adm {d' : 3 ≤ d} (hEuclidean : Continuous E.val)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) :
    ∀ o ∈ Fib, ∃ c, F.Adm Mk c o := by
  intro o ho
  obtain ⟨j, δ, hδ, hclear⟩ := Mk.missed o ho
  have hmiss : Disjoint (Mk.m j).carrier (F.Tr o) := disjoint_left.mpr fun x hx hy => by
    have := hclear x hx x hy
    rw [dist_self] at this
    linarith
  obtain ⟨T₁, T₂, hT₁, hT₂, hT₁Ω, hT₂Ω, hT₁₂, hcl₁, hcl₂, hm₁, hm₂, h₁, h₂, h₃, h₄, hf₁,
    hf₂⟩ := s20_exists_certificate_tubes d' E hEuclidean hbox hdense hΩ hΩc (F.hZ o ho)
      (F.hTr o ho) (F.hTrZ o ho) (F.hWm o ho) (F.hWp o ho) (F.hFm o ho) (F.hFp o ho)
      (F.hWmWp o ho) (F.ham o ho) (F.hap o ho) (F.hamΩ o ho) (F.hapΩ o ho) (F.hnsm o ho)
      (F.hnsp o ho) (Mk.m j) (Mk.hu j) (Mk.huv j) (Mk.hv j)
      (Mk.hmΩ j) hmiss
  exact ⟨(j, T₁, T₂), hT₁, hT₂, hT₁Ω, hT₂Ω, hT₁₂, hm₁, hm₂, hcl₁, hcl₂, ⟨δ, hδ, hclear⟩,
    h₁, h₂, h₃, h₄, hf₁, hf₂⟩


theorem cost_eq (c : F.Cert Mk) (o : Ob) (h₁ : F.am o ∈ c.2.1) (h₂ : F.ap o ∈ c.2.2)
    (h₃ : (Mk.m c.1).curve 0 ∈ c.2.1) (h₄ : (Mk.m c.1).curve 1 ∈ c.2.2) :
    F.cost Mk c o = (E.internal c.2.1 (⟨F.am o, h₁⟩, ⟨(Mk.m c.1).curve 0, h₃⟩)).toReal +
      (E.len (Mk.m c.1).curve 0 1).toReal +
      (E.internal c.2.2 (⟨(Mk.m c.1).curve 1, h₄⟩, ⟨F.ap o, h₂⟩)).toReal := by
  unfold cost
  rw [dif_pos ⟨h₁, h₂, h₃, h₄⟩]

/-- Persistence of an admissible certificate near an obstacle of the fiber. -/
theorem persist : ∀ o ∈ Fib, ∀ c, F.Adm Mk c o → ∀ ε > 0,
    ∀ᶠ o' in 𝓝[Fib] o, F.Adm Mk c o' ∧ F.cost Mk c o' < F.cost Mk c o + ε := by
  intro o ho c hc ε hε
  obtain ⟨hT₁, hT₂, hT₁Ω, hT₂Ω, hT₁₂, hm₁, hm₂, ⟨δ₁, hδ₁, hcl₁⟩, ⟨δ₂, hδ₂, hcl₂⟩,
    ⟨δ₃, hδ₃, hcl₃⟩, h₁, h₂, h₃, h₄, hf₁, hf₂⟩ := hc
  set m₀ := F.margin
  have hm₀ := F.margin_pos
  filter_upwards [F.anchor_m o ho c.2.1 hT₁ h₁ (ε / 3) (by positivity),
    F.anchor_p o ho c.2.2 hT₂ h₂ (ε / 3) (by positivity),
    F.forbm_usc o ho (min δ₁ m₀ / 2) (by positivity),
    F.forbp_usc o ho (min δ₂ m₀ / 2) (by positivity),
    F.trace_usc o ho (min δ₃ m₀ / 2) (by positivity)] with o' ⟨h₁', he₁⟩ ⟨h₂', he₂⟩ hu₁ hu₂ hu₃
  have hclear : ∀ {δ : ℝ} {A B B' : Set (Rd d)}, 0 < δ → A ⊆ Ω →
      (∀ x ∈ A, ∀ y ∈ B, δ ≤ dist x y) →
      (∀ x ∈ B', (∃ y ∈ B, dist x y < min δ m₀ / 2) ∨ ∀ z ∈ Ω, m₀ ≤ dist x z) →
      ∀ x ∈ A, ∀ y ∈ B', min δ m₀ / 2 ≤ dist x y := by
    intro δ A B B' hδ hAΩ hAB hB' x hx y' hy'
    have h1 : min δ m₀ ≤ δ := min_le_left _ _
    have h2 : min δ m₀ ≤ m₀ := min_le_right _ _
    have h0 : 0 < min δ m₀ := lt_min hδ hm₀
    rcases hB' y' hy' with ⟨y, hy, hyy⟩ | hfar
    · have := hAB x hx y hy
      have htri := dist_triangle x y' y
      linarith
    · rw [dist_comm]
      have := hfar x (hAΩ hx)
      linarith
  have hf₁' : E.internal c.2.1 (⟨F.am o', h₁'⟩, ⟨(Mk.m c.1).curve 0, h₃⟩) ≤
      E.internal c.2.1 (⟨F.am o', h₁'⟩, ⟨F.am o, h₁⟩) +
        E.internal c.2.1 (⟨F.am o, h₁⟩, ⟨(Mk.m c.1).curve 0, h₃⟩) :=
    E.internal_triangle _ _ _ _
  have hf₂' : E.internal c.2.2 (⟨(Mk.m c.1).curve 1, h₄⟩, ⟨F.ap o', h₂'⟩) ≤
      E.internal c.2.2 (⟨(Mk.m c.1).curve 1, h₄⟩, ⟨F.ap o, h₂⟩) +
        E.internal c.2.2 (⟨F.ap o, h₂⟩, ⟨F.ap o', h₂'⟩) :=
    E.internal_triangle _ _ _ _
  have hfin₁ : E.internal c.2.1 (⟨F.am o', h₁'⟩, ⟨(Mk.m c.1).curve 0, h₃⟩) < ∞ :=
    lt_of_le_of_lt hf₁' (ENNReal.add_lt_top.mpr ⟨he₁.trans ENNReal.ofReal_lt_top, hf₁⟩)
  have hfin₂ : E.internal c.2.2 (⟨(Mk.m c.1).curve 1, h₄⟩, ⟨F.ap o', h₂'⟩) < ∞ :=
    lt_of_le_of_lt hf₂' (ENNReal.add_lt_top.mpr ⟨hf₂, he₂.trans ENNReal.ofReal_lt_top⟩)
  refine ⟨⟨hT₁, hT₂, hT₁Ω, hT₂Ω, hT₁₂, hm₁, hm₂,
    ⟨min δ₁ m₀ / 2, by positivity, hclear hδ₁ hT₁Ω hcl₁ hu₁⟩,
    ⟨min δ₂ m₀ / 2, by positivity, hclear hδ₂ hT₂Ω hcl₂ hu₂⟩,
    ⟨min δ₃ m₀ / 2, by positivity, hclear hδ₃ (Mk.hmΩ c.1) hcl₃ hu₃⟩, h₁', h₂',
    h₃, h₄, hfin₁, hfin₂⟩, ?_⟩
  rw [F.cost_eq Mk c o' h₁' h₂' h₃ h₄, F.cost_eq Mk c o h₁ h₂ h₃ h₄]
  have t1 : (E.internal c.2.1 (⟨F.am o', h₁'⟩, ⟨(Mk.m c.1).curve 0, h₃⟩)).toReal ≤
      ε / 3 + (E.internal c.2.1 (⟨F.am o, h₁⟩, ⟨(Mk.m c.1).curve 0, h₃⟩)).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨he₁.trans ENNReal.ofReal_lt_top,
      hf₁⟩).ne hf₁'
    rw [ENNReal.toReal_add (he₁.trans ENNReal.ofReal_lt_top).ne hf₁.ne] at this
    have hlt := (ENNReal.toReal_lt_toReal (he₁.trans ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr he₁
    rw [ENNReal.toReal_ofReal (by positivity)] at hlt
    linarith
  have t2 : (E.internal c.2.2 (⟨(Mk.m c.1).curve 1, h₄⟩, ⟨F.ap o', h₂'⟩)).toReal ≤
      (E.internal c.2.2 (⟨(Mk.m c.1).curve 1, h₄⟩, ⟨F.ap o, h₂⟩)).toReal + ε / 3 := by
    have := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hf₂,
      he₂.trans ENNReal.ofReal_lt_top⟩).ne hf₂'
    rw [ENNReal.toReal_add hf₂.ne (he₂.trans ENNReal.ofReal_lt_top).ne] at this
    have hlt := (ENNReal.toReal_lt_toReal (he₂.trans ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr he₂
    rw [ENNReal.toReal_ofReal (by positivity)] at hlt
    linarith
  linarith

/-- An admissible certificate bounds an actual protected replacement. -/
theorem replacement_of_adm (hEuclidean : Continuous E.val) {o : Ob} (ho : o ∈ Fib)
    {c : F.Cert Mk} (hc : F.Adm Mk c o) :
    ∃ R : S16JoiningArc E, ∃ zm ∈ F.Wm o, ∃ zp ∈ F.Wp o, R.curve 0 = zm ∧ R.curve 1 = zp ∧
      R.carrier ⊆ Ω ∧ (∀ t ∈ Ioo (0 : ℝ) 1, R.curve t ∉ F.Tr o) ∧
      (Mk.m c.1).curve '' Icc (Mk.u c.1) (Mk.v c.1) ⊆ R.carrier ∧
      E.len R.curve 0 1 ≤ ENNReal.ofReal (F.cost Mk c o + 2) := by
  obtain ⟨hT₁, hT₂, hT₁Ω, hT₂Ω, hT₁₂, hm₁, hm₂, ⟨δ₁, hδ₁, hcl₁⟩, ⟨δ₂, hδ₂, hcl₂⟩,
    ⟨δ₃, hδ₃, hcl₃⟩, h₁, h₂, h₃, h₄, hf₁, hf₂⟩ := hc
  have hdisj : ∀ {δ : ℝ} {A B : Set (Rd d)}, 0 < δ → (∀ x ∈ A, ∀ y ∈ B, δ ≤ dist x y) →
      Disjoint A B := fun hδ h => disjoint_left.mpr fun x hx hy => by
    have := h x hx x hy
    rw [dist_self] at this
    linarith
  set I₁ := E.internal c.2.1 (⟨F.am o, h₁⟩, ⟨(Mk.m c.1).curve 0, h₃⟩)
  set I₂ := E.internal c.2.2 (⟨(Mk.m c.1).curve 1, h₄⟩, ⟨F.ap o, h₂⟩)
  have hlt₁ : I₁ < ENNReal.ofReal (I₁.toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hf₁.ne]
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hlt₂ : I₂ < ENNReal.ofReal (I₂.toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hf₂.ne]
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨R, zm, hzm, zp, hzp, hR0, hR1, hRΩ, hRavoid, hRmid, hRlen⟩ :=
    s20_replacement_of_tubes E hEuclidean (F.hTr o ho) (F.hWm o ho) (F.hWp o ho) (Mk.m c.1)
      (Mk.hu c.1)
      (Mk.huv c.1) (Mk.hv c.1) (Mk.hmΩ c.1) (hdisj hδ₃ hcl₃) hT₁Ω hT₂Ω hT₁₂
      (hdisj hδ₁ hcl₁) (hdisj hδ₂ hcl₂) hm₁ hm₂ h₁ h₂ (F.ham o ho) (F.hap o ho)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h₃ h₄ hlt₁ hlt₂
  refine ⟨R, zm, hzm, zp, hzp, hR0, hR1, hRΩ, hRavoid, hRmid, hRlen.trans ?_⟩
  rw [F.cost_eq Mk c o h₁ h₂ h₃ h₄]
  have hL : E.len (Mk.m c.1).curve 0 1 = ENNReal.ofReal (E.len (Mk.m c.1).curve 0 1).toReal :=
    (ENNReal.ofReal_toReal (Mk.m c.1).finite).symm
  conv_lhs => rw [hL]
  rw [← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-- SV-20.7: on the compact window fiber the certified cost is finite, upper
semicontinuous and bounded, and a uniform `K` bounds the length of an actual protected
replacement for every obstacle of the fiber. -/
theorem certified_detour_cost (hd : 3 ≤ d) (hEuclidean : Continuous E.val)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hFib : IsCompact Fib) :
    UpperSemicontinuousOn (F.certifiedCost Mk) Fib ∧ BddAbove (F.certifiedCost Mk '' Fib) ∧
    ∃ K : ℝ, ∀ o ∈ Fib, ∃ R : S16JoiningArc E, ∃ zm ∈ F.Wm o, ∃ zp ∈ F.Wp o,
      R.curve 0 = zm ∧ R.curve 1 = zp ∧ R.carrier ⊆ Ω ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, R.curve t ∉ F.Tr o) ∧
      (∃ j, (Mk.m j).curve '' Icc (Mk.u j) (Mk.v j) ⊆ R.carrier) ∧
      E.len R.curve 0 1 ≤ ENNReal.ofReal K := by
  have hex := F.exists_adm Mk (d' := hd) hEuclidean hbox hdense hΩ hΩc
  have husc := s20_certifiedCost_usc (F.cost_nonneg Mk) hex (F.persist Mk)
  have hbdd := s20_certifiedCost_bddAbove hFib (F.cost_nonneg Mk) hex (F.persist Mk)
  refine ⟨husc, hbdd, ?_⟩
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨B + 3, fun o ho => ?_⟩
  obtain ⟨c, hc, hlt⟩ := s20_exists_cert_lt (hex o ho) one_pos
  obtain ⟨R, zm, hzm, zp, hzp, hR0, hR1, hRΩ, hRavoid, hRmid, hRlen⟩ :=
    F.replacement_of_adm Mk hEuclidean ho hc
  have hFo : F.certifiedCost Mk o ≤ B := hB ⟨o, ho, rfl⟩
  refine ⟨R, zm, hzm, zp, hzp, hR0, hR1, hRΩ, hRavoid, ⟨c.1, hRmid⟩, hRlen.trans
    (ENNReal.ofReal_le_ofReal ?_)⟩
  change F.cost Mk c o < s20CertifiedCost (F.Adm Mk) (F.cost Mk) o + 1 at hlt
  change s20CertifiedCost (F.Adm Mk) (F.cost Mk) o ≤ B at hFo
  linarith

end S20ObstacleFamily

#print axioms S20ObstacleFamily.persist
#print axioms S20ObstacleFamily.certified_detour_cost

end PositiveQMetric
