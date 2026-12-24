import ChargeContinuity.C3Meas

/-!
# `StC3`, part 2: the pieces of one path in a closed set `{p ≤ f}`

`exists_pieces`: finitely many disjoint closed time intervals (components of `{s : p ≤ f(P s)}`) which contain finitely many given times and all times with `q ≤ f(P s)`. An interval ends at the level `p` or at an end of the path.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open NonposCharge.Proofs (isCurve_continuousOn)
open ChargeContinuity.Skel (IsPath)
open scoped ENNReal

namespace ChargeContinuity.C3
variable {d : ℕ} {D : ExtMetric (Space d)} {P : ℝ → Space d} {u v p q : ℝ}

/-- the component of a time `s` with `p ≤ g s` -/
theorem exists_component {g : ℝ → ℝ} (hg : ContinuousOn g (Icc u v)) {s : ℝ} (hs : s ∈ Icc u v) (hp : p ≤ g s) :
    ∃ e : ℝ × ℝ, connectedComponentIn {r | r ∈ Icc u v ∧ p ≤ g r} s = Icc e.1 e.2 ∧ u ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ v ∧ (∀ r ∈ Icc e.1 e.2, p ≤ g r) ∧
      (e.1 = u ∨ g e.1 = p) ∧ (e.2 = v ∨ g e.2 = p) ∧ s ∈ Icc e.1 e.2 := by
  set T : Set ℝ := {r | r ∈ Icc u v ∧ p ≤ g r} with hT
  have hTc : IsClosed T := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsT : s ∈ T := ⟨hs, hp⟩
  set K := connectedComponentIn T s with hK
  have hsK : s ∈ K := mem_connectedComponentIn hsT
  have hKT : K ⊆ T := connectedComponentIn_subset _ _
  have hKp : IsPreconnected K := isPreconnected_connectedComponentIn
  have hmax : ∀ B : Set ℝ, IsPreconnected B → B ⊆ T → (B ∩ K).Nonempty → B ⊆ K := fun B hB hBT ⟨x, hxB, hxK⟩ => by
    have h1 : K = connectedComponentIn T x := connectedComponentIn_eq hxK
    rw [h1]; exact hB.subset_connectedComponentIn hxB hBT
  have hKcl : IsClosed K := by
    refine isClosed_of_closure_subset ?_
    exact hmax _ hKp.closure (closure_minimal hKT hTc) ⟨s, subset_closure hsK, hsK⟩
  have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset hKcl fun r hr => (hKT hr).1
  have hKI : K = Icc (sInf K) (sSup K) := eq_Icc_of_connected_compact ⟨⟨s, hsK⟩, hKp⟩ hKc
  have h0 : sInf K ∈ K := hKc.sInf_mem ⟨s, hsK⟩
  have h1 : sSup K ∈ K := hKc.sSup_mem ⟨s, hsK⟩
  have hle : ∀ r ∈ K, sInf K ≤ r ∧ r ≤ sSup K := fun r hr => by rw [hKI] at hr; exact hr
  -- near a point of `K` above the level, all times are in `K`
  have hloc : ∀ x ∈ K, g x ≠ p → ∃ δ > 0, ∀ y ∈ Icc u v, |y - x| < δ → y ∈ K := fun x hx hne => by
    have h2 : p < g x := lt_of_le_of_ne (hKT hx).2 hne.symm
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 ((hg x (hKT hx).1).eventually (lt_mem_nhds h2))
    refine ⟨δ, hδ, fun y hy hyx => hmax (uIcc x y) isPreconnected_uIcc (fun r hr => ?_) ⟨x, left_mem_uIcc, hx⟩ right_mem_uIcc⟩
    have h4 : r ∈ Icc u v := (ordConnected_Icc.uIcc_subset (hKT hx).1 hy) hr
    refine ⟨h4, le_of_lt (h3 ⟨?_, h4⟩)⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_sub_left_of_mem_uIcc hr).trans_lt hyx
  refine ⟨(sInf K, sSup K), hKI, (hKT h0).1.1, (hle _ h0).2, (hKT h1).1.2, fun r hr => (hKT (hKI ▸ hr : r ∈ K)).2, ?_, ?_, hle s hsK⟩
  · by_contra h
    obtain ⟨h2, h3⟩ := not_or.1 h
    obtain ⟨δ, hδ, h4⟩ := hloc _ h0 h3
    have h5 : u < sInf K := lt_of_le_of_ne (hKT h0).1.1 (Ne.symm h2)
    have h6 : max u (sInf K - δ / 2) < sInf K := max_lt h5 (by linarith)
    have h7 := (hle _ (h4 (max u (sInf K - δ / 2)) ⟨le_max_left _ _, h6.le.trans (hKT h0).1.2⟩ (by rw [abs_lt]; constructor <;> linarith [le_max_right u (sInf K - δ / 2)]))).1
    exact absurd h6 (not_lt.2 h7)
  · by_contra h
    obtain ⟨h2, h3⟩ := not_or.1 h
    obtain ⟨δ, hδ, h4⟩ := hloc _ h1 h3
    have h5 : sSup K < v := lt_of_le_of_ne (hKT h1).1.2 h2
    have h6 : sSup K < min v (sSup K + δ / 2) := lt_min h5 (by linarith)
    have h7 := (hle _ (h4 (min v (sSup K + δ / 2)) ⟨(hKT h1).1.1.trans h6.le, min_le_left _ _⟩ (by rw [abs_lt]; constructor <;> linarith [min_le_right v (sSup K + δ / 2)]))).2
    exact absurd h6 (not_lt.2 h7)

/-- **The pieces of one path** in `{p ≤ f}` which contain the times in `F` or reach `{q ≤ f}`, `p < q`: finitely many. -/
theorem exists_pieces (hD : Reg D) (h : IsPath D P u v) {f : Space d → ℝ} (hf : Continuous f) (hpq : p < q) (F : Finset ℝ) (hF : ∀ s ∈ F, s ∈ Icc u v ∧ p ≤ f (P s)) :
    ∃ I : Finset (ℝ × ℝ), (∀ e ∈ I, u ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ v) ∧ (∀ e ∈ I, ∀ r ∈ Icc e.1 e.2, p ≤ f (P r)) ∧
      (∀ e ∈ I, (e.1 = u ∨ f (P e.1) = p) ∧ (e.2 = v ∨ f (P e.2) = p)) ∧ ((I : Set (ℝ × ℝ)).Pairwise fun e e' => Disjoint (Icc e.1 e.2) (Icc e'.1 e'.2)) ∧
      (∀ s ∈ F, ∃ e ∈ I, s ∈ Icc e.1 e.2) ∧ ∀ s ∈ Icc u v, q ≤ f (P s) → ∃ e ∈ I, s ∈ Icc e.1 e.2 := by
  classical
  have hP := isCurve_continuousOn hD h.curve
  have hg : ContinuousOn (fun r => f (P r)) (Icc u v) := hf.comp_continuousOn hP
  have key := fun (s : ℝ) (hs : s ∈ Icc u v ∧ p ≤ f (P s)) => exists_component hg hs.1 hs.2
  choose! c hc using key
  set O : Set ℝ := {s | s ∈ Icc u v ∧ q ≤ f (P s)} with hO
  have hO' : ∀ s ∈ O, s ∈ Icc u v ∧ p ≤ f (P s) := fun s hs => ⟨hs.1, hpq.le.trans hs.2⟩
  -- two intervals are equal or disjoint
  have hdis : ∀ s s', (s ∈ Icc u v ∧ p ≤ f (P s)) → (s' ∈ Icc u v ∧ p ≤ f (P s')) → c s ≠ c s' → Disjoint (Icc (c s).1 (c s).2) (Icc (c s').1 (c s').2) := fun s s' hs hs' hne => by
    refine disjoint_left.2 fun r hr hr' => hne ?_
    obtain ⟨a1, -, a3, -⟩ := hc s hs
    obtain ⟨b1, -, b3, -⟩ := hc s' hs'
    rw [← a1] at hr; rw [← b1] at hr'
    have h1 := (connectedComponentIn_eq hr).trans (connectedComponentIn_eq hr').symm
    rw [a1, b1] at h1
    exact Prod.ext ((csInf_Icc a3).symm.trans ((congrArg sInf h1).trans (csInf_Icc b3))) ((csSup_Icc a3).symm.trans ((congrArg sSup h1).trans (csSup_Icc b3)))
  have hfin : (c '' O).Finite := by
    have h1 : c '' O ⊆ {(u, v)} ∪ {e | e ∈ c '' O ∧ (f (P e.1) = p ∨ f (P e.2) = p)} := fun e he => by
      obtain ⟨s, hs, rfl⟩ := he
      obtain ⟨-, -, -, -, -, a6, a7, -⟩ := hc s (hO' s hs)
      by_cases h2 : f (P (c s).1) = p ∨ f (P (c s).2) = p
      · exact Or.inr ⟨mem_image_of_mem c hs, h2⟩
      · obtain ⟨h3, h4⟩ := not_or.1 h2
        exact Or.inl (Prod.ext (a6.resolve_right h3) (a7.resolve_right h4))
    refine ((finite_singleton _).union ?_).subset h1
    have hA : IsCompact (P '' Icc u v ∩ {x | f x = p}) := (isCompact_Icc.image_of_continuousOn hP).inter_right (isClosed_eq hf continuous_const)
    have hB : IsClosed {x | q ≤ f x} := isClosed_le continuous_const hf
    refine finite_coe_iff.1 (A7.finite_crossings (ι := {e | e ∈ c '' O ∧ (f (P e.1) = p ∨ f (P e.2) = p)}) (s := fun e => e.1.1) (t := fun e => e.1.2) hD h.curve h.finite hA hB
      (disjoint_left.2 fun x hx hx' => absurd (show q ≤ f x from hx') (not_le.2 (hx.2.trans_lt hpq))) ?_ ?_ ?_)
    · rintro ⟨e, ⟨s, hs, rfl⟩, -⟩
      obtain ⟨-, a2, a3, a4, -⟩ := hc s (hO' s hs)
      exact ⟨a2, a3, a4⟩
    · intro x y hne
      obtain ⟨e, ⟨s, hs, rfl⟩, _h⟩ := x
      obtain ⟨e', ⟨s', hs', rfl⟩, _h'⟩ := y
      exact (hdis s s' (hO' s hs) (hO' s' hs') fun h2 => hne (Subtype.ext h2)).mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    · rintro ⟨e, ⟨s, hs, rfl⟩, h2⟩
      obtain ⟨-, a2, a3, a4, -, -, -, a8⟩ := hc s (hO' s hs)
      rcases h2 with h2 | h2
      · exact ⟨_, left_mem_Icc.2 a3, s, a8, ⟨mem_image_of_mem P ⟨a2, a3.trans a4⟩, h2⟩, hs.2⟩
      · exact ⟨_, right_mem_Icc.2 a3, s, a8, ⟨mem_image_of_mem P ⟨a2.trans a3, a4⟩, h2⟩, hs.2⟩
  have hI : ∀ e ∈ F.image c ∪ hfin.toFinset, ∃ s, (s ∈ Icc u v ∧ p ≤ f (P s)) ∧ c s = e := fun e he => by
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 he; exact ⟨s, hF s hs, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := hfin.mem_toFinset.1 he; exact ⟨s, hO' s hs, rfl⟩
  refine ⟨F.image c ∪ hfin.toFinset, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he e' he' hne => ?_, fun s hs => ?_, fun s hs hq => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := hI e he
    obtain ⟨-, a2, a3, a4, -⟩ := hc s hs
    exact ⟨a2, a3, a4⟩
  · obtain ⟨s, hs, rfl⟩ := hI e he
    exact (hc s hs).2.2.2.2.1
  · obtain ⟨s, hs, rfl⟩ := hI e he
    obtain ⟨-, -, -, -, -, a6, a7, -⟩ := hc s hs
    exact ⟨a6, a7⟩
  · obtain ⟨s, hs, rfl⟩ := hI e he
    obtain ⟨s', hs', rfl⟩ := hI e' he'
    exact hdis s s' hs hs' hne
  · exact ⟨c s, Finset.mem_union_left _ (Finset.mem_image_of_mem c hs), (hc s (hF s hs)).2.2.2.2.2.2.2⟩
  · exact ⟨c s, Finset.mem_union_right _ (hfin.mem_toFinset.2 (mem_image_of_mem c ⟨hs, hq⟩)), (hc s ⟨hs, hpq.le.trans hq⟩).2.2.2.2.2.2.2⟩

end ChargeContinuity.C3
