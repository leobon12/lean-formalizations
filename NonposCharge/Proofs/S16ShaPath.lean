import NonposCharge.Proofs.S04Aco
import NonposCharge.Proofs.S09LocPoly
import PositiveQMetric.S06.GraphPath

/-!
# Joining polygonal paths (for Propositions 16.19 and 5.6)

`Joined ξ f V x y c`: there is a polygonal path from `x` to `y` in `V` with `len_f ≤ c`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPP (polygonPath segPath concatPath)
open scoped ENNReal

namespace NonposCharge.Proofs.Sha

variable {d : ℕ} {ξ : ℝ} {f : Space d → ℝ} {V : Set (Space d)}

/-- There is a polygonal path from `x` to `y` in `V` with `len_f ≤ c`. -/
def Joined (ξ : ℝ) (f : Space d → ℝ) (V : Set (Space d)) (x y : Space d) (c : ℝ≥0∞) : Prop :=
  ∃ Q : ℝ → Space d, IsPolygonal Q x y ∧ MapsTo Q (Icc 0 1) V ∧ weightedLength ξ f Q ≤ c

theorem Joined.mono {W : Set (Space d)} {x y : Space d} {c c' : ℝ≥0∞} (h : Joined ξ f V x y c) (hV : V ⊆ W) (hc : c ≤ c') :
    Joined ξ f W x y c' := by
  obtain ⟨Q, h1, h2, h3⟩ := h
  exact ⟨Q, h1, h2.mono_right hV, h3.trans hc⟩

theorem Joined.mem {x y : Space d} {c : ℝ≥0∞} (h : Joined ξ f V x y c) : x ∈ V ∧ y ∈ V := by
  obtain ⟨Q, h1, h2, -⟩ := h
  exact (IsPolygonal.isPcw h1).mem_of_mapsTo h2

/-- A segment in a convex set. -/
theorem joined_seg (hf : Continuous f) (hV : Convex ℝ V) {x y : Space d} (hx : x ∈ V) (hy : y ∈ V) {B : ℝ}
    (hB : ∀ z ∈ V, Real.exp (ξ * f z) ≤ B) : Joined ξ f V x y (ENNReal.ofReal (B * ‖y - x‖)) := by
  have hm := HigherDimLFPP.mapsTo_segPath hV hx hy
  refine ⟨concatPath (segPath x y) (polygonPath (fun _ => y) 0), isPolygonal_cons x ⟨0, fun _ => y, rfl, rfl, rfl⟩,
    HigherDimLFPP.mapsTo_concatPath hm (HigherDimLFPP.mapsTo_segPath hV hy hy), ?_⟩
  have h1 := HigherDimLFPP.isPcwC1Path_segPath x y
  have h2 := HigherDimLFPP.isPcwC1Path_segPath y y
  change lfppLen ξ f (concatPath (segPath x y) (segPath y y)) ≤ _
  rw [lfppLen_eq_ofReal hf (h1.concat h2), HigherDimLFPP.lfppLength_concatPath hf h1 h2, HigherDimLFPP.lfppLength_segPath_self,
    add_zero]
  exact ENNReal.ofReal_le_ofReal (HigherDimLFPP.lfppLength_segPath_le hf x y fun u hu => hB _ (hm hu))

theorem joined_self {x : Space d} (hx : x ∈ V) : Joined ξ f V x x 0 := by
  refine ⟨polygonPath (fun _ => x) 0, ⟨0, fun _ => x, rfl, rfl, rfl⟩, fun u _ => ?_, ?_⟩
  · simpa [polygonPath, segPath] using hx
  · have h : ∀ u, deriv (segPath x x) u = 0 := fun u => by rw [HigherDimLFPP.deriv_segPath, sub_self]
    change lfppLen ξ f (segPath x x) ≤ 0
    simp [lfppLen, h]

/-- Concatenation. -/
theorem Joined.trans (hf : Continuous f) {x y z : Space d} {c c' : ℝ≥0∞} (h : Joined ξ f V x y c) (h' : Joined ξ f V y z c') :
    Joined ξ f V x z (c + c') := by
  obtain ⟨Q', hQ', hm', hl'⟩ := h'
  obtain ⟨_, ⟨N, p, rfl, rfl, rfl⟩, hm, hl⟩ := h
  suffices H : ∃ Q : ℝ → Space d, IsPolygonal Q (p 0) z ∧ MapsTo Q (Icc 0 1) V ∧
      weightedLength ξ f Q ≤ weightedLength ξ f (polygonPath p N) + weightedLength ξ f Q' by
    obtain ⟨Q, h1, h2, h3⟩ := H
    exact ⟨Q, h1, h2, h3.trans (add_le_add hl hl')⟩
  clear hl
  induction N generalizing p with
  | zero => exact ⟨Q', hQ', hm', le_add_self⟩
  | succ n ih =>
    have hs := HigherDimLFPP.isPcwC1Path_segPath (p 0) (p 1)
    have hr := HigherDimLFPP.isPcwC1Path_polygonPath (fun i => p (i + 1)) n
    have h12 : segPath (p 0) (p 1) 1 = polygonPath (fun i => p (i + 1)) n 0 := hs.target.trans hr.source.symm
    have hm1 : MapsTo (segPath (p 0) (p 1)) (Icc 0 1) V := fun u hu => by
      have h := hm (⟨by linarith [hu.1], by linarith [hu.2]⟩ : u / 2 ∈ Icc (0 : ℝ) 1)
      change concatPath _ _ (u / 2) ∈ V at h
      rw [HigherDimLFPP.concatPath_eqOn_left _ _ (by simp only [mem_Iic]; linarith [hu.2] : u / 2 ∈ Iic (1 / 2 : ℝ))] at h
      simpa [mul_div_cancel₀] using h
    have hm2 : MapsTo (polygonPath (fun i => p (i + 1)) n) (Icc 0 1) V := fun u hu => by
      have h := hm (⟨by linarith [hu.1], by linarith [hu.2]⟩ : (u + 1) / 2 ∈ Icc (0 : ℝ) 1)
      change concatPath _ _ ((u + 1) / 2) ∈ V at h
      rw [HigherDimLFPP.concatPath_eqOn_right h12 (by simp only [mem_Ici]; linarith [hu.1] : (u + 1) / 2 ∈ Ici (1 / 2 : ℝ))] at h
      have he : 2 * ((u + 1) / 2) - 1 = u := by ring
      simpa only [he] using h
    obtain ⟨Q, h1, h2, h3⟩ := ih (fun i => p (i + 1)) hQ' hm2
    refine ⟨concatPath (segPath (p 0) (p 1)) Q, isPolygonal_cons _ h1, HigherDimLFPP.mapsTo_concatPath hm1 h2, ?_⟩
    rw [lfppLen_concatPath ξ hf hs (IsPolygonal.isPcw h1)]
    change _ ≤ weightedLength ξ f (concatPath _ _) + _
    rw [lfppLen_concatPath ξ hf hs hr, add_assoc]
    exact add_le_add le_rfl h3

/-- An edge of finite cost in a cube is replaced by a path in the cube. -/
theorem joined_of_dist_lt (hf : Continuous f) {z : Space d} {r : ℝ} (hr : 0 < r) {x y : Space d} {c : ℝ≥0∞}
    (h : weightedDistanceIn ξ f (cbox z r) x y < c) : Joined ξ f (cbox z r) x y c := by
  rw [weightedDistanceIn_eq_iInf_ratPoly (openOrConvex_cbox z hr) hf.continuousOn] at h
  obtain ⟨q, hq⟩ := iInf_lt_iff.1 h
  obtain ⟨hqV, hq⟩ := iInf_lt_iff.1 hq
  exact ⟨_, ⟨q.1 + 1, HigherDimLFPP.ratVert x y q, HigherDimLFPP.ratVert_zero x y q, HigherDimLFPP.ratVert_last x y q, rfl⟩, hqV.2, hq.le⟩

/-- A chain of edges. -/
theorem joined_chain (hf : Continuous f) {α : Type*} {R : α → α → Prop} {g : α → Space d} {c : ℝ≥0∞} :
    ∀ (γ : List α) (u v : α), γ.IsChain R → γ.head? = some u → γ.getLast? = some v → (∀ a ∈ γ, g a ∈ V) →
      (∀ a ∈ γ, ∀ b ∈ γ, R a b → Joined ξ f V (g a) (g b) c) → Joined ξ f V (g u) (g v) (γ.length * c)
  | [], _, _, _, h, _, _, _ => by simp at h
  | [a], u, v, _, h1, h2, hm, _ => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
    subst h1; subst h2
    exact (joined_self (hm a (by simp))).mono subset_rfl zero_le
  | a :: b :: l, u, v, hc, h1, h2, hm, he => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at h2
    have ih := joined_chain hf (b :: l) b v hc.2 rfl h2 (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      fun x hx y hy => he x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    refine ((he a (by simp) b (by simp) hc.1).trans hf ih).mono subset_rfl (le_of_eq ?_)
    rw [List.length_cons (a := a)]; push_cast; ring

end NonposCharge.Proofs.Sha
