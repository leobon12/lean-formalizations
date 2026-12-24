import AlmostSureLFPP.SkelJ1

/-!
# Step J2, part 1: exit times, the count of balanced radii, arms

For a finite curve `P` on `[s,e]` which starts near `z` let `ex r` be its first exit time from the open cube of radius `r`. A radius `r` is balanced if `len[s, ex r] ≥ θ len[s, ex 2r]`. If the radii have ratios `≥ 2`, the
lengths up to the exits are nested, so at most `n₁` radii are not balanced. At a balanced radius the curve has an arm whose start comes after `ex r`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Fst
variable {d : ℕ}

/-! ### Cubes -/

theorem obox_sub {z : Space d} {r s : ℝ} (h : r ≤ s) : obox z r ⊆ obox z s := fun _ hx i => (hx i).trans_le h

theorem cbox_comm {x y : Space d} {r : ℝ} (h : x ∈ cbox y r) : y ∈ cbox x r := fun i => by rw [abs_sub_comm]; exact h i

theorem cbox_tri {x y z : Space d} {r s t : ℝ} (h1 : x ∈ cbox y r) (h2 : y ∈ cbox z s) (h : r + s ≤ t) : x ∈ cbox z t := fun i => by
  have h3 := abs_add_le (x i - y i) (y i - z i)
  rw [sub_add_sub_cancel] at h3
  linarith [h1 i, h2 i]

theorem obox_tri {x y z : Space d} {r s t : ℝ} (h1 : x ∈ cbox y r) (h2 : y ∈ obox z s) (h : r + s ≤ t) : x ∈ obox z t := fun i => by
  have h3 := abs_add_le (x i - y i) (y i - z i)
  rw [sub_add_sub_cancel] at h3
  linarith [h1 i, h2 i]

/-! ### First exit -/

/-- first exit time from the open cube -/
def ex (P : ℝ → Space d) (s e : ℝ) (z : Space d) (r : ℝ) : ℝ := sInf {t | t ∈ Icc s e ∧ P t ∉ obox z r}

section Exit
variable {P : ℝ → Space d} {s e : ℝ} {z : Space d} {r r' : ℝ}

theorem isCompact_out (hc : ContinuousOn P (Icc s e)) (z : Space d) (r : ℝ) : IsCompact {t | t ∈ Icc s e ∧ P t ∉ obox z r} :=
  isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc (HigherDimLFPP.DGZ.isOpen_obox z r).isClosed_compl) fun _ h => h.1

theorem ex_mem (hc : ContinuousOn P (Icc s e)) (hse : s ≤ e) (he : P e ∉ obox z r) : ex P s e z r ∈ Icc s e ∧ P (ex P s e z r) ∉ obox z r :=
  (isCompact_out hc z r).sInf_mem ⟨e, right_mem_Icc.2 hse, he⟩

theorem mem_of_lt_ex {t : ℝ} (ht : t ∈ Icc s e) (h : t < ex P s e z r) : P t ∈ obox z r := by
  by_contra hn
  exact absurd (csInf_le ⟨s, fun _ h => h.1.1⟩ (show t ∈ {t | t ∈ Icc s e ∧ P t ∉ obox z r} from ⟨ht, hn⟩)) (not_le.2 h)

theorem ex_mono (hc : ContinuousOn P (Icc s e)) (hse : s ≤ e) (h : r ≤ r') (he : P e ∉ obox z r') : ex P s e z r ≤ ex P s e z r' :=
  csInf_le ⟨s, fun _ h => h.1.1⟩ ⟨(ex_mem hc hse he).1, fun h1 => (ex_mem hc hse he).2 (obox_sub h h1)⟩

theorem ex_cbox (hc : ContinuousOn P (Icc s e)) (hse : s ≤ e) (hs : P s ∈ obox z r) (he : P e ∉ obox z r) : P (ex P s e z r) ∈ cbox z r := by
  obtain ⟨h1, h2⟩ := ex_mem hc hse he
  have hlt : s < ex P s e z r := lt_of_le_of_ne h1.1 fun h => h2 (h ▸ hs)
  have hcl : IsClosed {t | t ∈ Icc s e ∧ P t ∈ cbox z r} := hc.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_cbox z r).isClosed
  have hsub : Ico s (ex P s e z r) ⊆ {t | t ∈ Icc s e ∧ P t ∈ cbox z r} := fun t ht =>
    have h3 : t ∈ Icc s e := ⟨ht.1, ht.2.le.trans h1.2⟩
    ⟨h3, fun i => (mem_of_lt_ex h3 ht.2 i).le⟩
  have h4 := hcl.closure_subset_iff.2 hsub
  rw [closure_Ico hlt.ne] at h4
  exact (h4 (right_mem_Icc.2 hlt.le)).2

/-- **Last arm**: the arm which starts at the last visit of `Q_r(z)`; after its start the curve stays outside the open cube. -/
theorem last_arm {X : ExtMetric (Space d)} (hX : EucCont X) (hP : X.IsCurve P s e) (hL : X.len P s e ≠ ∞) (hr : 0 < r) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc s e) (hs : P t₀ ∈ cbox z r) (he : P e ∉ obox z (2 * r)) :
    ∃ u v, t₀ ≤ u ∧ u ≤ v ∧ v ≤ e ∧ IsArm X z r P u v ∧ ∀ t ∈ Icc u e, P t ∉ obox z r := by
  have hc := hX P s e hP hL
  have hcomp : IsCompact {t | t ∈ Icc s e ∧ P t ∈ cbox z r} :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_cbox z r).isClosed) fun _ h => h.1
  have hu := hcomp.sSup_mem ⟨_, ht₀, hs⟩
  have hle : ∀ t ∈ {t | t ∈ Icc s e ∧ P t ∈ cbox z r}, t ≤ sSup {t | t ∈ Icc s e ∧ P t ∈ cbox z r} := fun t ht => le_csSup ⟨e, fun _ h => h.1.2⟩ ht
  set u := sSup {t | t ∈ Icc s e ∧ P t ∈ cbox z r} with hudef
  have hu2 : P u ∈ obox z (2 * r) := fun i => (hu.2 i).trans_lt (by linarith)
  have hue : u < e := lt_of_le_of_ne hu.1.2 fun h => he (h ▸ hu2)
  have hout : ∀ t ∈ Icc u e, P t ∉ obox z r := by
    have hcl : IsClosed {t | t ∈ Icc s e ∧ P t ∈ (obox z r)ᶜ} := hc.preimage_isClosed_of_isClosed isClosed_Icc (HigherDimLFPP.DGZ.isOpen_obox z r).isClosed_compl
    have hsub : Ioc u e ⊆ {t | t ∈ Icc s e ∧ P t ∈ (obox z r)ᶜ} := fun t ht =>
      ⟨⟨hu.1.1.trans ht.1.le, ht.2⟩, fun h => absurd (hle t ⟨⟨hu.1.1.trans ht.1.le, ht.2⟩, fun i => (h i).le⟩) (not_le.2 ht.1)⟩
    have h4 := hcl.closure_subset_iff.2 hsub
    rw [closure_Ioc hue.ne] at h4
    exact fun t ht => (h4 ht).2
  have hcu : ContinuousOn P (Icc u e) := hc.mono (Icc_subset_Icc_left hu.1.1)
  obtain ⟨h1, h2⟩ := ex_mem hcu hue.le he
  have h3 := ex_cbox hcu hue.le hu2 he
  refine ⟨u, _, hle _ ⟨ht₀, hs⟩, h1.1, h1.2, ⟨⟨Bind.isCurve_sub hP hu.1.1 h1.1 h1.2, ne_top_of_le_ne_top hL (Bind.len_mono X P hu.1.1 h1.2), fun t ht => ⟨?_, hout t ⟨ht.1, ht.2.trans h1.2⟩⟩⟩,
    ⟨hu.2, hout u (left_mem_Icc.2 hue.le)⟩, ⟨h3, h2⟩⟩, hout⟩
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h]; exact h3
  · exact fun i => (mem_of_lt_ex ⟨ht.1, ht.2.trans h1.2⟩ h i).le

/-- The curve up to the exit from `Q_{2r}(z)` contains an arm which starts after the exit from `Q_r(z)`. -/
theorem exists_arm {X : ExtMetric (Space d)} (hX : EucCont X) (hP : X.IsCurve P s e) (hL : X.len P s e ≠ ∞) (hr : 0 < r) (hs : P s ∈ obox z r) (he : P e ∉ obox z (2 * r)) :
    ∃ u v, ex P s e z r ≤ u ∧ u ≤ v ∧ v ≤ ex P s e z (2 * r) ∧ IsArm X z r P u v := by
  have hc := hX P s e hP hL
  have hse := hP.1
  have he1 : P e ∉ obox z r := fun h => he (obox_sub (by linarith) h)
  obtain ⟨h1, h2⟩ := ex_mem hc hse he
  obtain ⟨u, v, h3, h4, h5, h6, -⟩ := last_arm hX (Bind.isCurve_sub hP le_rfl h1.1 h1.2) (ne_top_of_le_ne_top hL (Bind.len_mono X P le_rfl h1.2)) hr
    ⟨(ex_mem hc hse he1).1.1, ex_mono hc hse (by linarith : r ≤ 2 * r) he⟩ (ex_cbox hc hse hs he1) h2
  exact ⟨u, v, h3, h4, h5, h6⟩

end Exit

/-! ### Counting -/

theorem nested {θ μ : ℝ} (hθ : 0 < θ) {f g : ℝ → ℝ} (S : Finset ℝ) : ∀ L : ℝ, μ ≤ L → (∀ r ∈ S, μ ≤ f r) → (∀ r ∈ S, g r ≤ L) → (∀ r ∈ S, f r < θ * g r) →
    (∀ r ∈ S, ∀ r' ∈ S, r < r' → g r ≤ f r') → μ ≤ θ ^ S.card * L := by
  classical
  induction S using Finset.induction_on_max with
  | empty => intro L hL _ _ _ _; simpa using hL
  | insert m S hm ih =>
    intro L hL h1 h2 h3 h4
    have hmS : m ∉ S := fun h => lt_irrefl _ (hm m h)
    have hmi := Finset.mem_insert_self m S
    have hsub : ∀ r ∈ S, r ∈ insert m S := fun r hr => Finset.mem_insert_of_mem hr
    have h5 := ih (f m) (h1 m hmi) (fun r hr => h1 r (hsub r hr)) (fun r hr => h4 r (hsub r hr) m hmi (hm r hr)) (fun r hr => h3 r (hsub r hr))
      fun r hr r' hr' => h4 r (hsub r hr) r' (hsub r' hr')
    have h6 : f m ≤ θ * L := (h3 m hmi).le.trans (by gcongr; exact h2 m hmi)
    rw [Finset.card_insert_of_notMem hmS, pow_succ, mul_assoc]
    exact h5.trans (by gcongr)

theorem card_le {θ μ L : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hμ : 0 < μ) {n k : ℕ} (h : μ ≤ θ ^ k * L) (hL : L ≤ μ * θ⁻¹ ^ n) : k ≤ n := by
  by_contra hk
  push Not at hk
  have h1 : μ ≤ θ ^ k * (μ * θ⁻¹ ^ n) := h.trans (by gcongr)
  have h2 : θ ^ k * (μ * θ⁻¹ ^ n) = μ * θ ^ (k - n) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
    rw [show n + j + 1 - n = j + 1 by omega, inv_pow, show n + j + 1 = n + (j + 1) by ring, pow_add]
    field_simp
  have h3 : θ ^ (k - n) < 1 := pow_lt_one₀ hθ.le hθ1 (by omega)
  rw [h2] at h1
  nlinarith

/-- **Balanced radii**: at all but `n₁` of the radii `P` has an arm `[u,v]` in the shell with `len[s,u] ≥ θ len[s,v]`; also `len[s,v] ≥ μ`. -/
theorem balanced {X : ExtMetric (Space d)} (hX : EucCont X) {P : ℝ → Space d} {s e : ℝ} (hP : X.IsCurve P s e) (hL : X.len P s e ≠ ∞) {θ μ r₀ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hμ : 0 < μ) (hr₀ : 0 < r₀)
    {z : Space d} (hs : P s ∈ cbox z (r₀ / 10)) {S : Finset ℝ} (hS : ∀ r ∈ S, r₀ ≤ r) (hsep : ∀ r ∈ S, ∀ r' ∈ S, r < r' → 100 * r ≤ r') (he : ∀ r ∈ S, P e ∉ obox z (2 * r))
    (hw : ∀ t ∈ Icc s e, Wide P s t (r₀ / 2) → ENNReal.ofReal μ ≤ X.len P s t) {n : ℕ} (hn : (X.len P s e).toReal ≤ μ * θ⁻¹ ^ n) :
    ∃ B : Finset ℝ, B.card ≤ n ∧ ∀ r ∈ S, r ∉ B → ∃ u v, s ≤ u ∧ u ≤ v ∧ v ≤ e ∧ IsArm X z r P u v ∧ θ * (X.len P s v).toReal ≤ (X.len P s u).toReal ∧ μ ≤ (X.len P s u).toReal := by
  classical
  have hc := hX P s e hP hL
  have hse := hP.1
  have hfin : ∀ t, t ≤ e → X.len P s t ≠ ∞ := fun t ht => ne_top_of_le_ne_top hL (Bind.len_mono X P le_rfl ht)
  have hmono : ∀ t t', t ≤ t' → t' ≤ e → (X.len P s t).toReal ≤ (X.len P s t').toReal := fun t t' h h' => ENNReal.toReal_mono (hfin t' h') (Bind.len_mono X P le_rfl h)
  have hs' : ∀ r ∈ S, P s ∈ obox z r := fun r hr i => (hs i).trans_lt (by linarith [hS r hr])
  have he' : ∀ r ∈ S, P e ∉ obox z r := fun r hr h => he r hr (obox_sub (by linarith [hS r hr]) h)
  let f : ℝ → ℝ := fun r => (X.len P s (ex P s e z r)).toReal
  let g : ℝ → ℝ := fun r => (X.len P s (ex P s e z (2 * r))).toReal
  have hf : ∀ r ∈ S, μ ≤ f r := fun r hr => by
    obtain ⟨h1, h2⟩ := ex_mem hc hse (he' r hr)
    refine (ENNReal.ofReal_le_iff_le_toReal (hfin _ h1.2)).1 (hw _ h1 ⟨s, left_mem_Icc.2 h1.1, _, right_mem_Icc.2 h1.1, fun h => h2 fun i => ?_⟩)
    have h3 := abs_add_le (P (ex P s e z r) i - P s i) (P s i - z i)
    rw [sub_add_sub_cancel] at h3
    linarith [h i, hs i, hS r hr]
  have hg : ∀ r ∈ S, g r ≤ (X.len P s e).toReal := fun r hr => hmono _ _ (ex_mem hc hse (he r hr)).1.2 le_rfl
  refine ⟨S.filter fun r => f r < θ * g r, ?_, fun r hr hb => ?_⟩
  · rcases (S.filter fun r => f r < θ * g r).eq_empty_or_nonempty with h0 | ⟨r, hr⟩
    · rw [h0]; simp
    have hr := (Finset.mem_filter.1 hr).1
    refine card_le hθ hθ1 hμ (nested (f := f) (g := g) hθ _ _ (((hf r hr).trans (hmono _ _ (ex_mem hc hse (he' r hr)).1.2 le_rfl))) ?_ ?_ ?_ ?_) hn
    · exact fun r hr => hf r (Finset.mem_filter.1 hr).1
    · exact fun r hr => hg r (Finset.mem_filter.1 hr).1
    · exact fun r hr => (Finset.mem_filter.1 hr).2
    · intro r hr r' hr' hlt
      have h1 := (Finset.mem_filter.1 hr).1
      have h2 := (Finset.mem_filter.1 hr').1
      exact hmono _ _ (ex_mono hc hse (by linarith [hsep r h1 r' h2 hlt, hS r h1]) (he' r' h2)) (ex_mem hc hse (he' r' h2)).1.2
  · have h1 : θ * g r ≤ f r := not_lt.1 fun h => hb (Finset.mem_filter.2 ⟨hr, h⟩)
    obtain ⟨u, v, h2, h3, h3', h4⟩ := exists_arm hX hP hL (hr₀.trans_le (hS r hr)) (hs' r hr) (he r hr)
    have h5 := (ex_mem hc hse (he r hr)).1.2
    have h6 := hmono _ _ h2 (h3.trans (h3'.trans h5))
    exact ⟨u, v, (ex_mem hc hse (he' r hr)).1.1.trans h2, h3, h3'.trans h5, h4, ((mul_le_mul_of_nonneg_left (hmono _ _ h3' h5) hθ.le).trans h1).trans h6, (hf r hr).trans h6⟩

end AlmostSureLFPP.Fst
