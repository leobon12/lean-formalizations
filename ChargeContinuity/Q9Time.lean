import ChargeContinuity.Q3

/-!
# `StQ9`, part 1: the times

* `exists_rise`, `exists_drop`: a function which goes from `≤ α` to `≥ β` (or back) has a crossing of `[α,β]`, and is `≤ β` before the end of the crossing (after its beginning).
* `comb`: the choice of at most two jumps. `Cm`, `Cp` are the compact sets of contacts of the two labels, `J c c'` is "between `c` and `c'` the path stays in `d₀ ≤ 3w₀`". If contacts with different labels are never related by `J`, then two intervals, each with both ends of one label,
cover every time which lies between two related contacts. No components are counted: the first jump goes from the first to the last contact of its label, the second one from the first later contact of the other label to the last one.
-/

set_option autoImplicit false
open Set

namespace ChargeContinuity.Q9

theorem exists_rise {g : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (hαβ : α < β) (ha : g a ≤ α) (hb : β ≤ g b) :
    ∃ u v, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ g u = α ∧ g v = β ∧ (∀ t ∈ Icc u v, g t ∈ Icc α β) ∧ ∀ t ∈ Icc a v, g t ≤ β := by
  have hcl : IsCompact (Icc a b ∩ g ⁻¹' Ici β) := isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨w, ⟨hwI, hwβ⟩, hwmin⟩ := hcl.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, hb⟩
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := Q3.exists_levels hwI.1 (hg.mono (Icc_subset_Icc le_rfl hwI.2)) ha hαβ hwβ
  refine ⟨u, v, h1, h2.le, h3.trans hwI.2, h4, h5, h6, fun t ht => ?_⟩
  by_contra h
  have h7 := hwmin ⟨⟨ht.1, ht.2.trans (h3.trans hwI.2)⟩, (not_le.1 h).le⟩
  have h8 : t = v := le_antisymm ht.2 (h3.trans h7)
  exact h (h8 ▸ h5.le)

theorem exists_drop {g : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (hαβ : α < β) (ha : β ≤ g a) (hb : g b ≤ α) :
    ∃ u v, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ g u = β ∧ g v = α ∧ (∀ t ∈ Icc u v, g t ∈ Icc α β) ∧ ∀ t ∈ Icc u b, g t ≤ β := by
  have hmap : MapsTo (fun t : ℝ => a + b - t) (Icc a b) (Icc a b) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7⟩ := exists_rise (g := fun t => g (a + b - t)) hab (hg.comp (by fun_prop) hmap) hαβ (by simpa using hb) (by simpa using ha)
  refine ⟨a + b - v, a + b - u, by linarith, by linarith, by linarith, h5, h4, fun t ht => ?_, fun t ht => ?_⟩
  · simpa using h6 (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · simpa using h7 (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- the conclusion of `comb` -/
def Jumps (Cm Cp Z : Set ℝ) : Prop := ∃ (k : ℕ) (σ σ' : Fin k → ℝ), k ≤ 2 ∧ (∀ i, σ i ≤ σ' i ∧ ((σ i ∈ Cm ∧ σ' i ∈ Cm) ∨ (σ i ∈ Cp ∧ σ' i ∈ Cp))) ∧ (∀ i j, i < j → σ' i ≤ σ j) ∧ ∀ τ ∈ Z, ∃ i, τ ∈ Icc (σ i) (σ' i)

theorem Jumps.swap {Cm Cp Z : Set ℝ} (h : Jumps Cp Cm Z) : Jumps Cm Cp Z := by
  obtain ⟨k, σ, σ', h1, h2, h3, h4⟩ := h
  exact ⟨k, σ, σ', h1, fun i => ⟨(h2 i).1, (h2 i).2.symm⟩, h3, h4⟩

theorem comb_aux {Cm Cp Z : Set ℝ} {J : ℝ → ℝ → Prop} (hm : IsCompact Cm) (hp : IsCompact Cp) (hJ : ∀ a b a', J a b → a ≤ a' → a' ≤ b → J a' b)
    (h1 : ∀ a ∈ Cm, ∀ b ∈ Cp, a ≤ b → ¬ J a b) (hZ : ∀ τ ∈ Z, ∃ c c', c ∈ Cm ∪ Cp ∧ c' ∈ Cm ∪ Cp ∧ c ≤ τ ∧ τ ≤ c' ∧ J c c')
    {a₁ : ℝ} (ha : IsLeast Cm a₁) (ha' : ∀ b ∈ Cp, a₁ ≤ b) : Jumps Cm Cp Z := by
  obtain ⟨b₁, hb₁, hbm⟩ := hm.exists_isGreatest ⟨a₁, ha.1⟩
  have hlow : ∀ c ∈ Cm ∪ Cp, a₁ ≤ c := fun c hc => hc.elim (fun h => ha.2 h) (ha' c)
  have hC : IsCompact (Cp ∩ Ici b₁) := hp.inter_right isClosed_Ici
  rcases (Cp ∩ Ici b₁).eq_empty_or_nonempty with he | hne
  · refine ⟨1, fun _ => a₁, fun _ => b₁, by norm_num, fun _ => ⟨ha.2 hb₁, .inl ⟨ha.1, hb₁⟩⟩, fun i j hij => absurd hij (by simp [Subsingleton.elim i j]), fun τ hτ => ⟨0, ?_⟩⟩
    obtain ⟨c, c', hc, hc', h2, h3, -⟩ := hZ τ hτ
    refine ⟨(hlow c hc).trans h2, h3.trans ?_⟩
    rcases hc' with h | h
    · exact hbm h
    · by_contra h4
      have : c' ∈ Cp ∩ Ici b₁ := ⟨h, (not_le.1 h4).le⟩
      rw [he] at this; exact this
  · obtain ⟨a₂, ha₂, ham⟩ := hC.exists_isLeast hne
    obtain ⟨b₂, hb₂, hbm₂⟩ := hC.exists_isGreatest hne
    refine ⟨2, ![a₁, a₂], ![b₁, b₂], le_rfl, fun i => ?_, fun i j hij => ?_, fun τ hτ => ?_⟩
    · fin_cases i
      · exact ⟨ha.2 hb₁, .inl ⟨ha.1, hb₁⟩⟩
      · exact ⟨ham hb₂, .inr ⟨ha₂.1, hb₂.1⟩⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact ha₂.2
    · obtain ⟨c, c', hc, hc', h2, h3, h4⟩ := hZ τ hτ
      rcases le_or_gt τ b₁ with h5 | h5
      · exact ⟨0, (hlow c hc).trans h2, h5⟩
      · have h6 : c' ∈ Cp := hc'.elim (fun h => absurd (hbm h) (not_le.2 (h5.trans_le h3))) id
        refine ⟨1, ?_, h3.trans (hbm₂ ⟨h6, (h5.trans_le h3).le⟩)⟩
        rcases hc with h | h
        · exact absurd h4 (h1 c h c' h6 (h2.trans h3))
        · rcases le_or_gt b₁ c with h7 | h7
          · exact (ham ⟨h, h7⟩).trans h2
          · exact absurd (hJ c c' b₁ h4 h7.le (h5.trans_le h3).le) (h1 b₁ hb₁ c' h6 (h5.trans_le h3).le)

/-- **At most two jumps.** -/
theorem comb {Cm Cp Z : Set ℝ} {J : ℝ → ℝ → Prop} (hm : IsCompact Cm) (hp : IsCompact Cp) (hJ : ∀ a b a', J a b → a ≤ a' → a' ≤ b → J a' b)
    (h1 : ∀ a ∈ Cm, ∀ b ∈ Cp, a ≤ b → ¬ J a b) (h2 : ∀ a ∈ Cp, ∀ b ∈ Cm, a ≤ b → ¬ J a b) (hZ : ∀ τ ∈ Z, ∃ c c', c ∈ Cm ∪ Cp ∧ c' ∈ Cm ∪ Cp ∧ c ≤ τ ∧ τ ≤ c' ∧ J c c') : Jumps Cm Cp Z := by
  have hZ' : ∀ τ ∈ Z, ∃ c c', c ∈ Cp ∪ Cm ∧ c' ∈ Cp ∪ Cm ∧ c ≤ τ ∧ τ ≤ c' ∧ J c c' := by rwa [union_comm Cp Cm]
  rcases Cm.eq_empty_or_nonempty with rfl | hne
  · rcases Cp.eq_empty_or_nonempty with rfl | hne'
    · refine ⟨0, Fin.elim0, Fin.elim0, by norm_num, fun i => i.elim0, fun i => i.elim0, fun τ hτ => ?_⟩
      obtain ⟨c, -, hc, -⟩ := hZ τ hτ
      simp at hc
    · obtain ⟨a, ha⟩ := hp.exists_isLeast hne'
      exact (comb_aux hp hm hJ h2 hZ' ha fun b hb => absurd hb (notMem_empty b)).swap
  · obtain ⟨a, ha⟩ := hm.exists_isLeast hne
    rcases Cp.eq_empty_or_nonempty with rfl | hne'
    · exact comb_aux hm hp hJ h1 hZ ha fun b hb => absurd hb (notMem_empty b)
    · obtain ⟨a', ha'⟩ := hp.exists_isLeast hne'
      rcases le_total a a' with h | h
      · exact comb_aux hm hp hJ h1 hZ ha fun b hb => h.trans (ha'.2 hb)
      · exact (comb_aux hp hm hJ h2 hZ' ha' fun b hb => h.trans (ha.2 hb)).swap

end ChargeContinuity.Q9
