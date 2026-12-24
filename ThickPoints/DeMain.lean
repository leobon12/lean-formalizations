import ThickPoints.DeLoop
import ThickPoints.DeGeom

/-!
# Step D4: simple closed curves from connecting paths

`main_D4_of : StD3 → StD4`. Two points `p`, `q` of `T` at the two ends of a strip `N` are joined in `N` and around it, in `W`;
the first path is replaced by an arc, and `exists_circle_of_arc_path` closes it up with a piece of the second one.
-/

open Set Topology
open scoped unitInterval

namespace ThickPoints.De

/-- The hypothesis of D4: any two points of a connected open set are joined in it by a path which is in `T` at all inner times. -/
def Joins {d : ℕ} (T : Set (Sp d)) : Prop :=
  ∀ U : Set (Sp d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U,
    ∃ P : C(I, Sp d), P 0 = x ∧ P 1 = y ∧ (∀ t, P t ∈ U) ∧ ∀ t, t ≠ 0 → t ≠ 1 → P t ∈ T

/-- Such a `T` meets every nonempty open set. -/
theorem Joins.dense {d : ℕ} {T : Set (Sp d)} (h : Joins T) {G : Set (Sp d)} (hG : IsOpen G) (hne : G.Nonempty) : ∃ x ∈ G, x ∈ T := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hG x hx
  obtain ⟨P, -, -, hU, hT⟩ := h (Metric.ball x ε) Metric.isOpen_ball ⟨⟨x, Metric.mem_ball_self hε⟩, (convex_ball x ε).isPreconnected⟩
    x (Metric.mem_ball_self hε) x (Metric.mem_ball_self hε)
  let t : I := ⟨1 / 2, by norm_num, by norm_num⟩
  exact ⟨P t, hb (hU t), hT t (fun e => by simpa [t] using congrArg Subtype.val e)
    (fun e => by have := congrArg Subtype.val e; norm_num [t] at this)⟩

/-- A path between two points of `T` stays in `T` also at its ends. -/
theorem Joins.path {d : ℕ} {T : Set (Sp d)} (h : Joins T) {U : Set (Sp d)} (hU : IsOpen U) (hc : IsConnected U) {x y : Sp d} (hx : x ∈ U)
    (hy : y ∈ U) (hxT : x ∈ T) (hyT : y ∈ T) : ∃ P : C(I, Sp d), P 0 = x ∧ P 1 = y ∧ range P ⊆ T ∩ U := by
  obtain ⟨P, h0, h1, hPU, hPT⟩ := h U hU hc x hx y hy
  refine ⟨P, h0, h1, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine ⟨?_, hPU t⟩
  by_cases e0 : t = 0
  · rwa [e0, h0]
  by_cases e1 : t = 1
  · rwa [e1, h1]
  exact hPT t e0 e1

/-- **D4 from D3.** -/
theorem main_D4_of (h3 : StD3) : StD4 := by
  intro d hd T hT U hU hUne
  replace hT : Joins T := hT
  obtain ⟨c, hc⟩ := hUne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU c hc
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ 4 * r = ε := ⟨ε / 4, by linarith, by ring⟩
  subst hrε
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  obtain ⟨p, ⟨hpN, hpi⟩, hpT⟩ := hT.dense (left_end c hij hr).1 (left_end c hij hr).2
  obtain ⟨q, ⟨hqN, hqi⟩, hqT⟩ := hT.dense (right_end c hij hr).1 (right_end c hij hr).2
  have hpi' : p i < c i - r := hpi
  have hqi' : c i + r < q i := hqi
  obtain ⟨P₁, a0, a1, hP₁⟩ := hT.path (isOpen_stripN c j r) (isConnected_stripN c j hr) hpN hqN hpT hqT
  obtain ⟨P₂, b0, b1, hP₂⟩ := hT.path (isOpen_aroundW c i j r) (isConnected_aroundW c hij hr) (Or.inl (Or.inl ⟨hpN.1, hpi⟩))
    (Or.inr ⟨hqN.1, hqi⟩) hpT hqT
  obtain ⟨A, hA, A0, A1, hAr⟩ := h3 (Sp d) P₁ (by rw [a0, a1]; rintro rfl; linarith)
  have hcont : Continuous fun x : Sp d => x i := by fun_prop
  obtain ⟨γ, hγ, hr'⟩ := exists_circle_of_arc_path h3 A P₂ hA (L := {x | x i ≤ c i - r}) (R := {x | c i + r ≤ x i})
    (isClosed_le hcont continuous_const) (isClosed_le continuous_const hcont)
    (disjoint_left.2 fun x (hx : x i ≤ c i - r) (hx' : c i + r ≤ x i) => by linarith)
    ⟨⟨0, by rw [A0, a0, b0]⟩, by rw [b0]; exact hpi'.le⟩ ⟨⟨1, by rw [A1, a1, b1]⟩, by rw [b1]; exact hqi'.le⟩
    fun t ht => inter_subset c i j r (hP₁ (hAr ht)).2 (hP₂ ⟨t, rfl⟩).2
  refine ⟨γ, hγ, hr'.trans (union_subset (fun x hx => ?_) fun x hx => ?_)⟩
  · have := hP₁ (hAr hx)
    exact ⟨this.1, hb this.2.1⟩
  · have := hP₂ hx
    refine ⟨this.1, hb ?_⟩
    rcases this.2 with (h | h) | h <;> exact h.1

end ThickPoints.De
