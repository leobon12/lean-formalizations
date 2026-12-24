import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue

/-!
# Layout of the corridors. Definitions and the crossing of the slab

Everything is stated in a real inner product space `V` with two orthonormal vectors `e₁, e₂`, so the frames `O e₁, O e₂` of the net of rotations are included. The first coordinate of `z` is `⟪e₁, z⟫`.
The left side (index `m`, "minus") belongs to `x`, the right side (index `p`, "plus") to `y`. The right side in the frame `e₁` is the left side in the frame `-e₁`.

* `Config`: the hypotheses (contacts `x, y`, regular points `gm, gp`, trial ball `B(o,r')`, ends `pm, pp` of the optimizer, `h₀`, `aS = a_*`).
* `width h₀ aS ρ = min(h₀, a_*, ρ)/40`: the one lower bound for all widths and distances.
* `lead e₁ g p`: the polygon `Λ`.
* `Layout`: the conclusion for sets `O₁, Om, Op, O₀`; `O₂ = Om ∪ Op ∪ O₀`.
* `Layout.crossing`, `Layout.crossing'`: a path in `O₂` between the two sides crosses the slab inside the central ball.
-/

set_option autoImplicit false
open Set Metric
open scoped RealInnerProductSpace

namespace ChargeContinuity.Q3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The point `(-0.12, p^⊥)` in the frame `e₁`. In the frame `-e₁` it is `(0.12, p^⊥)`. -/
noncomputable def corner (e₁ p : V) : V := p + (-(3 / 25) - ⟪e₁, p⟫) • e₁

/-- The lead `Λ₋ = [g, (-0.12, p^⊥)] ∪ [(-0.12, p^⊥), p]`. The right lead is `lead (-e₁) gp pp`. -/
def lead (e₁ g p : V) : Set V := segment ℝ g (corner e₁ p) ∪ segment ℝ (corner e₁ p) p

/-- The closed slab `[p₋,₁ + h₀, p₊,₁ - h₀]` inside the closed trial ball. -/
def slab (e₁ o pm pp : V) (r' h₀ : ℝ) : Set V := {z | z ∈ closedBall o r' ∧ ⟪e₁, pm⟫ + h₀ ≤ ⟪e₁, z⟫ ∧ ⟪e₁, z⟫ ≤ ⟪e₁, pp⟫ - h₀}

/-- The common lower bound `min(h₀, a_*, ρ)/40` for tube widths and gaps. -/
noncomputable def width (h₀ aS ρ : ℝ) : ℝ := min h₀ (min aS ρ) / 40

/-- **The hypotheses of `StQ3`.** `x = (-a, c, 0) + e`, `y = (a, c, 0) + e'` with `a ≥ a₁/2`, `c ≥ 0`, `|e|, |e'| ≤ 2η`, `η ≤ a₁/1000`. "`ρ ≪ a₁`" is `ρ ≤ a₁/100` and `ρ ≤ 1/100`. -/
structure Config (e₁ e₂ : V) (a₁ ρ s₀ : ℝ) (x y gm gp o pm pp : V) (r' h₀ aS : ℝ) : Prop where
  norm_e₁ : ‖e₁‖ = 1
  norm_e₂ : ‖e₂‖ = 1
  orth : ⟪e₁, e₂⟫ = 0
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ 1 / 100
  ρ_le_a₁ : ρ ≤ a₁ / 100
  norm_x : ‖x‖ = 1
  norm_y : ‖y‖ = 1
  frame : ∃ a c : ℝ, a₁ / 2 ≤ a ∧ 0 ≤ c ∧ ‖x - (-a • e₁ + c • e₂)‖ ≤ a₁ / 500 ∧ ‖y - (a • e₁ + c • e₂)‖ ≤ a₁ / 500
  le_s₀ : 1 - 10 * ρ ≤ s₀
  s₀_le : s₀ ≤ 1 - 9 * ρ
  norm_gm : ‖gm‖ = s₀
  norm_gp : ‖gp‖ = s₀
  near_gm : ‖gm - s₀ • x‖ ≤ ρ / 100
  near_gp : ‖gp - s₀ • y‖ ≤ ρ / 100
  /-- `B(o,r') ⊆ B(e₂/3, 1/100)`, see `trial_of_subset`. -/
  trial : ‖o - (1 / 3 : ℝ) • e₂‖ + r' ≤ 1 / 100
  pm_mem : pm ∈ closedBall o r'
  pp_mem : pp ∈ closedBall o r'
  h₀_pos : 0 < h₀
  h₀_lt : 2 * h₀ < ⟪e₁, pp⟫ - ⟪e₁, pm⟫
  aS_pos : 0 < aS

/-- **The conclusion of `StQ3`**, for `O₂ = Om ∪ Op ∪ O₀` and `w = width h₀ aS ρ`. -/
structure Layout (e₁ : V) (ρ s₀ : ℝ) (gm gp o pm pp : V) (r' h₀ aS : ℝ) (O₁ Om Op O₀ : Set V) : Prop where
  isOpen_O₁ : IsOpen O₁
  isOpen_Om : IsOpen Om
  isOpen_Op : IsOpen Op
  /-- The central set is an open ball, its closed ball lies in the open trial ball `B'`. -/
  O₀_eq : O₀ = ball o (r' - aS / 5)
  O₀_closed : closedBall o (r' - aS / 5) ⊆ ball o r'
  /-- `O₁ ⋐ O₂` with the gap `w`. -/
  gap : cthickening (width h₀ aS ρ) O₁ ⊆ Om ∪ Op ∪ O₀
  /-- `O₂` is outside `B_{1/10}` … -/
  hole : ∀ z ∈ Om ∪ Op ∪ O₀, 1 / 10 < ‖z‖
  /-- … and well inside the unit ball. -/
  inside : ∀ z ∈ Om ∪ Op ∪ O₀, ‖z‖ < 1 - 8 * ρ
  disjoint : Disjoint Om Op
  overlap_m : ∀ z ∈ Om ∩ ball o r', ⟪e₁, z⟫ < ⟪e₁, pm⟫ + h₀ / 2
  overlap_p : ∀ z ∈ Op ∩ ball o r', ⟪e₁, pp⟫ - h₀ / 2 < ⟪e₁, z⟫
  /-- `O₁` contains tubes about the leads and about `C'`. -/
  tube_m : cthickening (width h₀ aS ρ) (lead e₁ gm pm) ⊆ O₁ ∩ Om
  tube_p : cthickening (width h₀ aS ρ) (lead (-e₁) gp pp) ⊆ O₁ ∩ Op
  center : cthickening (width h₀ aS ρ) (closedBall o (r' - aS / 3)) ⊆ O₁ ∩ O₀
  /-- Entrance balls, of a radius which depends on `ρ` only. They do not meet the trial ball. -/
  entrance_m : ball gm (ρ / 4) ⊆ O₁ ∩ Om
  entrance_p : ball gp (ρ / 4) ⊆ O₁ ∩ Op
  entrance_m' : ball gm (ρ / 2) ⊆ Om \ closedBall o r'
  entrance_p' : ball gp (ρ / 2) ⊆ Op \ closedBall o r'
  /-- The leads have distance `≥ h₀` from the closed slab in the closed trial ball. -/
  slab_m : ∀ z ∈ lead e₁ gm pm, ∀ z' ∈ slab e₁ o pm pp r' h₀, h₀ ≤ dist z z'
  slab_p : ∀ z ∈ lead (-e₁) gp pp, ∀ z' ∈ slab e₁ o pm pp r' h₀, h₀ ≤ dist z z'
  /-- On the leads `d₀ = |z| - s₀` is `≤ -(3/10)` times the distance from the entrance. -/
  depth_m : ∀ z ∈ lead e₁ gm pm, ‖z‖ - s₀ ≤ -(3 / 10) * dist z gm
  depth_p : ∀ z ∈ lead (-e₁) gp pp, ‖z‖ - s₀ ≤ -(3 / 10) * dist z gp
  /-- The trial ball is deep inside. -/
  depth_center : ∀ z ∈ closedBall o r', 3 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 / 5

/-- Trimming to the last lower and the first upper level. -/
theorem exists_levels {f : ℝ → ℝ} {u v α β : ℝ} (huv : u ≤ v) (hf : ContinuousOn f (Icc u v)) (hu : f u ≤ α) (hαβ : α < β) (hv : β ≤ f v) :
    ∃ u' v', u ≤ u' ∧ u' < v' ∧ v' ≤ v ∧ f u' = α ∧ f v' = β ∧ ∀ t ∈ Icc u' v', f t ∈ Icc α β := by
  have hcl : IsCompact (Icc u v ∩ f ⁻¹' Ici β) := isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨v', ⟨hv'I, hv'β⟩, hv'min⟩ := hcl.exists_isLeast ⟨v, ⟨huv, le_rfl⟩, hv⟩
  have hv'β' : β ≤ f v' := hv'β
  have hf1 : ContinuousOn f (Icc u v') := hf.mono (Icc_subset_Icc le_rfl hv'I.2)
  have hcl2 : IsCompact (Icc u v' ∩ f ⁻¹' Iic α) := isCompact_Icc.of_isClosed_subset (hf1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨u', ⟨hu'I, hu'α⟩, hu'max⟩ := hcl2.exists_isGreatest ⟨u, ⟨le_rfl, hv'I.1⟩, hu⟩
  have hu'α' : f u' ≤ α := hu'α
  have hlt : u' < v' := lt_of_le_of_ne hu'I.2 (by rintro rfl; linarith)
  have hf2 : ContinuousOn f (Icc u' v') := hf1.mono (Icc_subset_Icc hu'I.1 le_rfl)
  have hvle : f v' ≤ β := by
    by_contra h
    push Not at h
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hlt.le hf2 ⟨by linarith, h.le⟩
    have := hv'min ⟨⟨hu'I.1.trans ht.1, ht.2.trans hv'I.2⟩, hte.ge⟩
    have : t = v' := le_antisymm ht.2 this
    subst this; linarith
  have hule : α ≤ f u' := by
    by_contra h
    push Not at h
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hlt.le hf2 ⟨h.le, by linarith⟩
    have := hu'max ⟨⟨hu'I.1.trans ht.1, ht.2⟩, hte.le⟩
    have : t = u' := le_antisymm this ht.1
    subst this; linarith
  refine ⟨u', v', hu'I.1, hlt, hv'I.2, le_antisymm hu'α' hule, le_antisymm hvle hv'β', fun t ht => ⟨?_, ?_⟩⟩
  · by_contra h
    push Not at h
    have := hu'max ⟨⟨hu'I.1.trans ht.1, ht.2⟩, h.le⟩
    have : t = u' := le_antisymm this ht.1
    subst this; linarith
  · by_contra h
    push Not at h
    have := hv'min ⟨⟨hu'I.1.trans ht.1, ht.2.trans hv'I.2⟩, h.le⟩
    have : t = v' := le_antisymm ht.2 this
    subst this; linarith

/-- The topological part: a path in `A ∪ B ∪ C`, all open, `A ∩ B = ∅`, from `A \ C` to `B \ C` has an open time interval in `C` which begins in `A` and ends in `B`. -/
theorem exists_passage {X : Type*} [TopologicalSpace X] {A B C : Set X} (hA : IsOpen A) (hB : IsOpen B) (hC : IsOpen C) (hAB : Disjoint A B)
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) (hmem : ∀ t ∈ Icc a b, γ t ∈ A ∪ B ∪ C) (ha : γ a ∈ A \ C) (hb : γ b ∈ B \ C) :
    ∃ u v, a < u ∧ u < v ∧ v < b ∧ (∀ t ∈ Icc u v, γ t ∈ C) ∧ γ u ∈ A ∧ γ v ∈ B := by
  have hdis : ∀ z, z ∈ A → z ∈ B → False := fun z h1 h2 => Set.disjoint_left.1 hAB h1 h2
  have hcl : IsCompact (Icc a b ∩ γ ⁻¹' (A ∪ C)ᶜ) := isCompact_Icc.of_isClosed_subset (hγ.preimage_isClosed_of_isClosed isClosed_Icc (hA.union hC).isClosed_compl) inter_subset_left
  obtain ⟨v, ⟨hvI, hvm⟩, hvmin⟩ := hcl.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, fun h => h.elim (fun h => hdis _ h hb.1) hb.2⟩
  have hvm' : γ v ∉ A ∪ C := hvm
  have hvB : γ v ∈ B := by rcases hmem v hvI with (h | h) | h; exacts [(hvm' (.inl h)).elim, h, (hvm' (.inr h)).elim]
  have hγ1 : ContinuousOn γ (Icc a v) := hγ.mono (Icc_subset_Icc le_rfl hvI.2)
  have hcl2 : IsCompact (Icc a v ∩ γ ⁻¹' (B ∪ C)ᶜ) := isCompact_Icc.of_isClosed_subset (hγ1.preimage_isClosed_of_isClosed isClosed_Icc (hB.union hC).isClosed_compl) inter_subset_left
  obtain ⟨u, ⟨huI, hum⟩, humax⟩ := hcl2.exists_isGreatest ⟨a, ⟨le_rfl, hvI.1⟩, fun h => h.elim (fun h => hdis _ ha.1 h) ha.2⟩
  have hum' : γ u ∉ B ∪ C := hum
  have huA : γ u ∈ A := by rcases hmem u ⟨huI.1, huI.2.trans hvI.2⟩ with (h | h) | h; exacts [h, (hum' (.inl h)).elim, (hum' (.inr h)).elim]
  have huv : u < v := lt_of_le_of_ne huI.2 (by rintro rfl; exact hdis _ huA hvB)
  have hmid : ∀ t ∈ Ioo u v, γ t ∈ C := fun t ht => by
    have h1 : γ t ∈ A ∪ C := by
      by_contra h
      exact absurd (hvmin ⟨⟨huI.1.trans ht.1.le, ht.2.le.trans hvI.2⟩, h⟩) (not_le.2 ht.2)
    have h2 : γ t ∈ B ∪ C := by
      by_contra h
      exact absurd (humax ⟨⟨huI.1.trans ht.1.le, ht.2.le⟩, h⟩) (not_le.2 ht.1)
    rcases h1 with h1 | h1
    · exact h2.elim (fun h2 => (hdis _ h1 h2).elim) id
    · exact h1
  have hγ2 : ContinuousOn γ (Icc u v) := hγ1.mono (Icc_subset_Icc huI.1 le_rfl)
  obtain ⟨u', hu', huu'⟩ : ∃ u' ∈ Ioo u v, γ u' ∈ A := by
    have h1 : ∀ᶠ t in nhdsWithin u (Ioi u), γ t ∈ A := by
      have := (hγ2 u ⟨le_rfl, huv.le⟩).mono_left (nhdsWithin_mono u Ioc_subset_Icc_self)
      rw [nhdsWithin_Ioc_eq_nhdsGT huv] at this
      exact this (hA.mem_nhds huA)
    obtain ⟨t, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT huv)).exists
    exact ⟨t, h3, h2⟩
  obtain ⟨v', hv', hvv'⟩ : ∃ v' ∈ Ioo u' v, γ v' ∈ B := by
    have h1 : ∀ᶠ t in nhdsWithin v (Iio v), γ t ∈ B := by
      have := (hγ2 v ⟨huv.le, le_rfl⟩).mono_left (nhdsWithin_mono v Ico_subset_Icc_self)
      rw [nhdsWithin_Ico_eq_nhdsLT huv] at this
      exact this (hB.mem_nhds hvB)
    obtain ⟨t, h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT hu'.2)).exists
    exact ⟨t, h3, h2⟩
  exact ⟨u', v', huI.1.trans_lt hu'.1, hv'.1, hv'.2.trans_le hvI.2, fun t ht => hmid t ⟨hu'.1.trans_le ht.1, ht.2.trans_lt hv'.2⟩, huu', hvv'⟩

section Crossing
variable {e₁ : V} {ρ s₀ : ℝ} {gm gp o pm pp : V} {r' h₀ aS : ℝ} {O₁ Om Op O₀ : Set V}

theorem Layout.isOpen_O₀ (L : Layout e₁ ρ s₀ gm gp o pm pp r' h₀ aS O₁ Om Op O₀) : IsOpen O₀ := by rw [L.O₀_eq]; exact isOpen_ball

theorem Layout.O₀_subset (L : Layout e₁ ρ s₀ gm gp o pm pp r' h₀ aS O₁ Om Op O₀) : O₀ ⊆ ball o r' := by rw [L.O₀_eq]; exact ball_subset_closedBall.trans L.O₀_closed

/-- **The consequence, from left to right.** A path in `O₂` from `Om \ O₀` to `Op \ O₀` contains a subpath in `O₀` (so in the open trial ball) which runs inside the slab from its lower face to its upper face. -/
theorem Layout.crossing (L : Layout e₁ ρ s₀ gm gp o pm pp r' h₀ aS O₁ Om Op O₀) (h₀pos : 0 < h₀) (hlt : 2 * h₀ < ⟪e₁, pp⟫ - ⟪e₁, pm⟫)
    {γ : ℝ → V} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) (hmem : ∀ t ∈ Icc a b, γ t ∈ Om ∪ Op ∪ O₀) (ha : γ a ∈ Om \ O₀) (hb : γ b ∈ Op \ O₀) :
    ∃ u v, a < u ∧ u < v ∧ v < b ∧ ⟪e₁, γ u⟫ = ⟪e₁, pm⟫ + h₀ ∧ ⟪e₁, γ v⟫ = ⟪e₁, pp⟫ - h₀ ∧ ∀ t ∈ Icc u v, γ t ∈ O₀ ∧ γ t ∈ slab e₁ o pm pp r' h₀ := by
  obtain ⟨u, v, hau, huv, hvb, hC, hu, hv⟩ := exists_passage L.isOpen_Om L.isOpen_Op L.isOpen_O₀ L.disjoint hab hγ hmem ha hb
  have h1 := L.overlap_m _ ⟨hu, L.O₀_subset (hC u ⟨le_rfl, huv.le⟩)⟩
  have h2 := L.overlap_p _ ⟨hv, L.O₀_subset (hC v ⟨huv.le, le_rfl⟩)⟩
  have hf : ContinuousOn (fun t => ⟪e₁, γ t⟫) (Icc u v) := ContinuousOn.inner continuousOn_const (hγ.mono (Icc_subset_Icc hau.le hvb.le))
  obtain ⟨u', v', h3, h4, h5, h6, h7, h8⟩ := exists_levels (α := ⟪e₁, pm⟫ + h₀) (β := ⟪e₁, pp⟫ - h₀) huv.le hf (by linarith) (by linarith) (by linarith)
  exact ⟨u', v', hau.trans_le h3, h4, h5.trans_lt hvb, h6, h7, fun t ht => ⟨hC t ⟨h3.trans ht.1, ht.2.trans h5⟩,
    ball_subset_closedBall (L.O₀_subset (hC t ⟨h3.trans ht.1, ht.2.trans h5⟩)), h8 t ht⟩⟩

/-- **The consequence, from right to left.** -/
theorem Layout.crossing' (L : Layout e₁ ρ s₀ gm gp o pm pp r' h₀ aS O₁ Om Op O₀) (h₀pos : 0 < h₀) (hlt : 2 * h₀ < ⟪e₁, pp⟫ - ⟪e₁, pm⟫)
    {γ : ℝ → V} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) (hmem : ∀ t ∈ Icc a b, γ t ∈ Om ∪ Op ∪ O₀) (ha : γ a ∈ Op \ O₀) (hb : γ b ∈ Om \ O₀) :
    ∃ u v, a < u ∧ u < v ∧ v < b ∧ ⟪e₁, γ u⟫ = ⟪e₁, pp⟫ - h₀ ∧ ⟪e₁, γ v⟫ = ⟪e₁, pm⟫ + h₀ ∧ ∀ t ∈ Icc u v, γ t ∈ O₀ ∧ γ t ∈ slab e₁ o pm pp r' h₀ := by
  have hmap : MapsTo (fun t : ℝ => a + b - t) (Icc a b) (Icc a b) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := L.crossing h₀pos hlt (γ := fun t => γ (a + b - t)) hab (hγ.comp (by fun_prop) hmap) (fun t ht => hmem _ (hmap ht)) (by simpa using hb) (by simpa using ha)
  exact ⟨a + b - v, a + b - u, by linarith, by linarith, by linarith, h5, h4, fun t ht => by
    simpa using h6 (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

end Crossing

end ChargeContinuity.Q3
