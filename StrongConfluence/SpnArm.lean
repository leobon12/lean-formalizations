import PositiveQMetric.S15.Span

/-!
# The visit spans, part 2: arms of a curve in a shell

The shell is given by a closed set `K` and an open set `O ⊇ K`; its open part is `O \ K`.
For cubes: `K = B̄_r(z)`, `O = B_R(z)`.  For the exterior version: `K` = complement of `B_R(z)`,
`O` = complement of `B̄_r(z)`.  Nothing else is used about the sets.
-/

set_option autoImplicit false
open Set Filter Topology PositiveQMetric
open scoped ENNReal

namespace StrongConfluence.Spn

variable {X : Type*} [TopologicalSpace X]

/-- An **arm** (crossing) of the shell `(K, O)`: a curve of finite `D`-length on `[a, b]`, continuous
also for the ambient topology, with one end on the frontier of `K`, the other one on the frontier
of `O` (in either order), which is in the open shell `O \ K` at all other times. -/
def IsArm (D : ExtMetric X) (K O : Set X) (P : ℝ → X) (a b : ℝ) : Prop :=
  a < b ∧ D.IsCurve P a b ∧ ContinuousOn P (Icc a b) ∧ D.len P a b < ∞ ∧
    ((P a ∈ frontier O ∧ P b ∈ frontier K) ∨ (P a ∈ frontier K ∧ P b ∈ frontier O)) ∧
    ∀ r ∈ Ioo a b, P r ∈ O \ K

/-- **Any two arms of the shell are joined at cost `≤ κ (ℓ₁ + ℓ₂) + y`.**  `E` is the distance in
which the connection is measured: `D` itself, an internal metric, a weighted metric.  Only the
infimum over the points of the two arms is bounded, it need not be attained. -/
def Joined (D : ExtMetric X) (E : X → X → ℝ≥0∞) (K O : Set X) (κ y : ℝ) : Prop :=
  ∀ (P : ℝ → X) (a b : ℝ) (Q : ℝ → X) (c d : ℝ), IsArm D K O P a b → IsArm D K O Q c d →
    ⨅ u ∈ Icc a b, ⨅ v ∈ Icc c d, E (P u) (Q v) ≤
      ENNReal.ofReal κ * (D.len P a b + D.len Q c d) + ENNReal.ofReal y

lemma Joined.mono {D : ExtMetric X} {E E' : X → X → ℝ≥0∞} {K O : Set X} {κ κ' y y' : ℝ}
    (h : Joined D E K O κ y) (hE : ∀ x z, E' x z ≤ E x z) (hκ : κ ≤ κ') (hy : y ≤ y') :
    Joined D E' K O κ' y' := fun P a b Q c d hP hQ =>
  (iInf₂_mono fun _ _ => iInf₂_mono fun _ _ => hE _ _).trans <| (h P a b Q c d hP hQ).trans <|
    add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hκ) le_rfl) (ENNReal.ofReal_le_ofReal hy)

/-- First hit of a closed set. -/
lemma exists_first_hit {f : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    {K : Set X} (hK : IsClosed K) (ha : f a ∉ K) (hb : f b ∈ K) :
    ∃ s ∈ Icc a b, a < s ∧ f s ∈ frontier K ∧ ∀ r ∈ Ico a s, f r ∉ K := by
  set A : Set ℝ := Icc a b ∩ f ⁻¹' K
  have hA : IsCompact A :=
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc hK)
      inter_subset_left
  have hne : A.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hs := hA.sInf_mem hne
  have hlt : ∀ r ∈ Ico a (sInf A), f r ∉ K := fun r hr hrK =>
    absurd (csInf_le hA.bddBelow ⟨⟨hr.1, hr.2.le.trans hs.1.2⟩, hrK⟩) (not_le.2 hr.2)
  have has : a < sInf A := lt_of_le_of_ne hs.1.1 fun h => ha (h ▸ hs.2)
  refine ⟨sInf A, hs.1, has, ?_, hlt⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hs.2, ?_⟩
  have hw : ContinuousWithinAt f (Ico a (sInf A)) (sInf A) :=
    (hf _ hs.1).mono fun r hr => ⟨hr.1, hr.2.le.trans hs.1.2⟩
  have hcl : sInf A ∈ closure (Ico a (sInf A)) := by
    rw [closure_Ico has.ne]; exact ⟨has.le, le_rfl⟩
  refine closure_mono ?_ (hw.mem_closure_image hcl)
  rintro _ ⟨r, hr, rfl⟩
  exact hlt r hr

/-- Last time outside an open set. -/
lemma exists_last_exit {f : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    {O : Set X} (hO : IsOpen O) (ha : f a ∉ O) (hb : f b ∈ O) :
    ∃ s ∈ Icc a b, s < b ∧ f s ∈ frontier O ∧ ∀ r ∈ Ioc s b, f r ∈ O := by
  have hmaps : MapsTo (fun r => a + b - r) (Icc a b) (Icc a b) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  obtain ⟨s, hs, has, hfr, h⟩ := exists_first_hit (f := fun r => f (a + b - r)) hab
    (hf.comp (by fun_prop) hmaps) hO.isClosed_compl (by simpa using hb) (by simpa using ha)
  refine ⟨a + b - s, hmaps hs, by linarith, by simpa using hfr, fun r hr => ?_⟩
  have := h (a + b - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  simpa using this

variable {D : ExtMetric X} {K O : Set X}

/-- An incoming arm: from outside `O` to `K`. -/
lemma exists_arm_in {P : ℝ → X} {a s : ℝ} (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O)
    (has : a ≤ s) (hP : D.IsCurve P a s) (hc : ContinuousOn P (Icc a s))
    (hfin : D.len P a s < ∞) (ha : P a ∉ O) (hs : P s ∈ K) :
    ∃ a' s', a ≤ a' ∧ s' ≤ s ∧ IsArm D K O P a' s' := by
  obtain ⟨s', hs', has', hfs, hout⟩ := exists_first_hit has hc hK (fun h => ha (hKO h)) hs
  have hsub : Icc a s' ⊆ Icc a s := Icc_subset_Icc le_rfl hs'.2
  have hs'K : P s' ∈ K := hK.frontier_subset hfs
  obtain ⟨a', ha', hlt, hfa, hin⟩ := exists_last_exit has'.le (hc.mono hsub) hO ha (hKO hs'K)
  have hsub' : Icc a' s' ⊆ Icc a s := Icc_subset_Icc ha'.1 hs'.2
  exact ⟨a', s', ha'.1, hs'.2, hlt, ⟨hlt.le, hP.2.mono hsub'⟩, hc.mono hsub',
    (eVariationOn.mono _ hsub').trans_lt hfin, Or.inl ⟨hfa, hfs⟩,
    fun r hr => ⟨hin r ⟨hr.1, hr.2.le⟩, hout r ⟨ha'.1.trans hr.1.le, hr.2⟩⟩⟩

/-- An outgoing arm: from `K` to outside `O`. -/
lemma exists_arm_out {P : ℝ → X} {t b : ℝ} (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O)
    (htb : t ≤ b) (hP : D.IsCurve P t b) (hc : ContinuousOn P (Icc t b))
    (hfin : D.len P t b < ∞) (ht : P t ∈ K) (hb : P b ∉ O) :
    ∃ t' b', t ≤ t' ∧ b' ≤ b ∧ IsArm D K O P t' b' := by
  obtain ⟨b', hb', htb', hfb, hin⟩ := exists_first_hit htb hc hO.isClosed_compl
    (not_not.2 (hKO ht)) hb
  have hsub : Icc t b' ⊆ Icc t b := Icc_subset_Icc le_rfl hb'.2
  rw [frontier_compl] at hfb
  have hb'O : P b' ∉ O := fun h => (hO.frontier_eq ▸ hfb).2 h
  obtain ⟨t', ht', hlt, hft, hout⟩ := exists_last_exit htb'.le (hc.mono hsub) hK.isOpen_compl
    (not_not.2 ht) (fun h => hb'O (hKO h))
  rw [frontier_compl] at hft
  have hsub' : Icc t' b' ⊆ Icc t b := Icc_subset_Icc ht'.1 hb'.2
  exact ⟨t', b', ht'.1, hb'.2, hlt, ⟨hlt.le, hP.2.mono hsub'⟩, hc.mono hsub',
    (eVariationOn.mono _ hsub').trans_lt hfin, Or.inr ⟨hft, hfb⟩,
    fun r hr => ⟨not_not.1 (hin r ⟨ht'.1.trans hr.1.le, hr.2⟩), hout r ⟨hr.1, hr.2.le⟩⟩⟩

/-- An arm run backwards is an arm. -/
lemma IsArm.reverse {P : ℝ → X} {a b : ℝ} (h : IsArm D K O P a b) :
    IsArm D K O (fun t => P (a + b - t)) a b := by
  obtain ⟨hab, hP, hc, hfin, hends, hin⟩ := h
  have hmaps : MapsTo (fun r => a + b - r) (Icc a b) (Icc a b) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨hab, ⟨hab.le, hP.2.comp (by fun_prop) hmaps⟩, hc.comp (by fun_prop) hmaps, ?_, ?_,
    fun r hr => hin _ ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩
  · rwa [D.len_reverse P hab.le]
  · simp only [add_sub_cancel_left, add_sub_cancel_right]
    exact hends.symm.imp And.symm And.symm

/-- The success property `AllArmAnnulus` of the libraries gives `Joined`, with `y = 0`. -/
theorem joined_of_allArmAnnulus (hK : IsClosed K) (hO : IsOpen O) {buffer : Set X} {κ : ℝ}
    (h : S15.AllArmAnnulus D K O buffer univ κ) :
    Joined D (fun x z => D (x, z)) K O κ 0 := by
  have hends : ∀ {P : ℝ → X} {a b : ℝ}, P a ∈ frontier K → P b ∈ frontier O →
      P a ∈ K ∧ P b ∉ O := fun h1 h2 =>
    ⟨hK.frontier_subset h1, fun h => (hO.frontier_eq ▸ h2).2 h⟩
  -- the statement for arms from `K` to the outside
  have key : ∀ (P : ℝ → X) (a b : ℝ) (Q : ℝ → X) (c d : ℝ), IsArm D K O P a b →
      IsArm D K O Q c d → P a ∈ frontier K → P b ∈ frontier O → Q c ∈ frontier K →
      Q d ∈ frontier O → ∃ u ∈ Icc a b, ∃ v ∈ Icc c d,
        D (P u, Q v) ≤ ENNReal.ofReal κ * (D.len P a b + D.len Q c d) := by
    intro P a b Q c d hP hQ h1 h2 h3 h4
    obtain ⟨u, hu, v, hv, γ, e, f, hγ, -, he, hf, hl⟩ := h P Q a b c d hP.2.1 hQ.2.1 hP.2.2.1
      hQ.2.2.1 hP.2.2.2.1 hQ.2.2.2.1 (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (hends h1 h2).1 (hends h1 h2).2 (hends h3 h4).1 (hends h3 h4).2
    refine ⟨u, hu, v, hv, le_trans ?_ hl⟩
    rw [← he, ← hf]
    exact D.le_len γ hγ.1
  -- orient both arms
  have orient : ∀ (P : ℝ → X) (a b : ℝ), IsArm D K O P a b → ∃ P' : ℝ → X, IsArm D K O P' a b ∧
      P' a ∈ frontier K ∧ P' b ∈ frontier O ∧ D.len P' a b = D.len P a b ∧
      ∀ u ∈ Icc a b, ∃ u' ∈ Icc a b, P' u = P u' := by
    intro P a b hP
    rcases hP.2.2.2.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, hP.reverse, by simpa using h2, by simpa using h1, D.len_reverse P hP.1.le,
        fun u hu => ⟨a + b - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩⟩
    · exact ⟨P, hP, h1, h2, rfl, fun u hu => ⟨u, hu, rfl⟩⟩
  intro P a b Q c d hP hQ
  obtain ⟨P', hP', p1, p2, pl, pu⟩ := orient P a b hP
  obtain ⟨Q', hQ', q1, q2, ql, qu⟩ := orient Q c d hQ
  obtain ⟨u, hu, v, hv, hle⟩ := key P' a b Q' c d hP' hQ' p1 p2 q1 q2
  obtain ⟨u', hu', eu⟩ := pu u hu
  obtain ⟨v', hv', ev⟩ := qu v hv
  rw [pl, ql, eu, ev] at hle
  exact (iInf₂_le_of_le u' hu' (iInf₂_le v' hv')).trans (hle.trans le_self_add)

end StrongConfluence.Spn
