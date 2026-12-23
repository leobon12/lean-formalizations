import NonposCharge.Proofs.S16ShaPath
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Geometry for Proposition 5.7 (`prop:cone`)

Reversal of polygonal paths, chains of cubes in a connected union, the closest point of a cube, and `P₀(k) 2^{-k}` is nonincreasing for large `k`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox latPt)
open HigherDimLFPP.Perc (Zd)
open HigherDimLFPP (polygonPath segPath concatPath revPath)
open scoped ENNReal

namespace NonposCharge.Proofs.Con

open Sha

variable {d : ℕ} {ξ : ℝ} {f : Space d → ℝ} {V : Set (Space d)}

/-! ### Reversal -/

/-- The two parts of a concatenation stay in the set. -/
theorem mapsTo_of_concat {γ₁ γ₂ : ℝ → Space d} (h12 : γ₁ 1 = γ₂ 0) (hm : MapsTo (concatPath γ₁ γ₂) (Icc 0 1) V) :
    MapsTo γ₁ (Icc 0 1) V ∧ MapsTo γ₂ (Icc 0 1) V := by
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have h := hm (⟨by linarith [hu.1], by linarith [hu.2]⟩ : u / 2 ∈ Icc (0 : ℝ) 1)
    rw [HigherDimLFPP.concatPath_eqOn_left _ _ (by simp only [mem_Iic]; linarith [hu.2] : u / 2 ∈ Iic (1 / 2 : ℝ))] at h
    simpa [mul_div_cancel₀] using h
  · have h := hm (⟨by linarith [hu.1], by linarith [hu.2]⟩ : (u + 1) / 2 ∈ Icc (0 : ℝ) 1)
    rw [HigherDimLFPP.concatPath_eqOn_right h12 (by simp only [mem_Ici]; linarith [hu.1] : (u + 1) / 2 ∈ Ici (1 / 2 : ℝ))] at h
    have he : 2 * ((u + 1) / 2) - 1 = u := by ring
    simpa only [he] using h

/-- A segment, reversed. -/
theorem joined_seg_symm (hf : Continuous f) {x y : Space d} (hm : MapsTo (segPath x y) (Icc 0 1) V) :
    Joined ξ f V y x (weightedLength ξ f (segPath x y)) := by
  have hr : segPath y x = revPath (segPath x y) := by
    funext u; simp only [segPath, revPath]; module
  have hm' : MapsTo (segPath y x) (Icc 0 1) V := hr ▸ HigherDimLFPP.mapsTo_revPath hm
  have hx : x ∈ V := by simpa using hm (left_mem_Icc.2 zero_le_one)
  have h1 := HigherDimLFPP.isPcwC1Path_segPath y x
  have h2 := HigherDimLFPP.isPcwC1Path_segPath x x
  refine ⟨concatPath (segPath y x) (polygonPath (fun _ => x) 0), isPolygonal_cons y ⟨0, fun _ => x, rfl, rfl, rfl⟩,
    HigherDimLFPP.mapsTo_concatPath hm' (fun u _ => by simpa [polygonPath, segPath] using hx), le_of_eq ?_⟩
  change lfppLen ξ f (concatPath (segPath y x) (segPath x x)) = lfppLen ξ f _
  rw [lfppLen_eq_ofReal hf (h1.concat h2), HigherDimLFPP.lfppLength_concatPath hf h1 h2, HigherDimLFPP.lfppLength_segPath_self,
    add_zero, lfppLen_eq_ofReal hf (HigherDimLFPP.isPcwC1Path_segPath x y), hr, HigherDimLFPP.lfppLength_revPath]

/-- `Joined` is symmetric. -/
theorem Joined.symm (hf : Continuous f) {x y : Space d} {c : ℝ≥0∞} (h : Joined ξ f V x y c) : Joined ξ f V y x c := by
  obtain ⟨_, ⟨N, p, rfl, rfl, rfl⟩, hm, hl⟩ := h
  refine Joined.mono ?_ subset_rfl hl
  clear hl
  induction N generalizing p with
  | zero =>
    have hx : p 0 ∈ V := by simpa [polygonPath] using hm (left_mem_Icc.2 zero_le_one)
    exact (joined_self hx).mono subset_rfl zero_le
  | succ n ih =>
    have hs := HigherDimLFPP.isPcwC1Path_segPath (p 0) (p 1)
    have hr := HigherDimLFPP.isPcwC1Path_polygonPath (fun i => p (i + 1)) n
    obtain ⟨hm1, hm2⟩ := mapsTo_of_concat (hs.target.trans hr.source.symm) hm
    refine ((ih (fun i => p (i + 1)) hm2).trans hf (joined_seg_symm hf hm1)).mono subset_rfl (le_of_eq ?_)
    change _ = weightedLength ξ f (concatPath _ _)
    rw [lfppLen_concatPath ξ hf hs hr, add_comm]

/-! ### `P₀(k) 2^{-k}` -/

theorem eval_mono {P : Polynomial ℝ} (h : ∀ i, 0 ≤ P.coeff i) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : P.eval x ≤ P.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy i) (h i)

theorem exists_eval_succ_le {P : Polynomial ℝ} (h : ∀ i, 0 ≤ P.coeff i) :
    ∃ m : ℕ, ∀ k : ℕ, m ≤ k → P.eval ((k : ℝ) + 1) ≤ 2 * P.eval (k : ℝ) := by
  refine ⟨2 * P.natDegree + 1, fun k hk => ?_⟩
  have hk' : 2 * (P.natDegree : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hn : (0 : ℝ) ≤ P.natDegree := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) < k := by linarith
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : (i : ℝ) ≤ P.natDegree := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : ((k : ℝ) + 1) ^ i ≤ 2 * (k : ℝ) ^ i := by
    have h2 : (k : ℝ) + 1 = (1 / k + 1) * k := by field_simp; ring
    rw [h2, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (1 / (k : ℝ) + 1) ^ i ≤ Real.exp (1 / k) ^ i := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) i
      _ = Real.exp (i * (1 / k)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by
          have h3 : (i : ℝ) * (1 / k) ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ hk0]; linarith
          linarith [Real.log_two_gt_d9])
      _ = 2 := Real.exp_log two_pos
  nlinarith [mul_le_mul_of_nonneg_left h1 (h i)]

/-! ### The closest point of a cube -/

/-- The point of `C_ρ(y)` which is closest to `x` in every coordinate. -/
def clampPt (y : Space d) (ρ : ℝ) (x : Space d) : Space d := WithLp.toLp 2 fun i => max (y i - ρ) (min (x i) (y i + ρ))

theorem clampPt_mem {y : Space d} {ρ : ℝ} (hρ : 0 ≤ ρ) (x : Space d) : clampPt y ρ x ∈ cbox y ρ := fun i => by
  change |max (y i - ρ) (min (x i) (y i + ρ)) - y i| ≤ ρ
  rw [abs_le]
  exact ⟨by linarith [le_max_left (y i - ρ) (min (x i) (y i + ρ))],
    by linarith [max_le (by linarith : y i - ρ ≤ y i + ρ) (min_le_right (x i) (y i + ρ))]⟩

theorem clampPt_near {y x : Space d} {r h : ℝ} (hh : 0 ≤ h) (hx : x ∈ cbox y r) : clampPt y (r - h) x ∈ cbox x h := fun i => by
  have h1 := abs_le.1 (hx i)
  change |max (y i - (r - h)) (min (x i) (y i + (r - h))) - x i| ≤ h
  rw [abs_le]
  constructor
  · have : x i - h ≤ min (x i) (y i + (r - h)) := le_min (by linarith) (by linarith)
    linarith [this.trans (le_max_right (y i - (r - h)) _)]
  · have : max (y i - (r - h)) (min (x i) (y i + (r - h))) ≤ x i + h := max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    linarith

/-! ### Chains of cubes -/

/-- The cube `s v + [0,s]^d`. -/
def lcube (s : ℝ) (v : Zd d) : Set (Space d) := {x | ∀ i, s * v i ≤ x i ∧ x i ≤ s * (v i + 1)}

theorem isClosed_lcube (s : ℝ) (v : Zd d) : IsClosed (lcube s v) := by
  have : lcube s v = ⋂ i, {x : Space d | s * v i ≤ x i ∧ x i ≤ s * (v i + 1)} := by ext x; simp [lcube]
  rw [this]
  refine isClosed_iInter fun i => ?_
  have hc : Continuous fun x : Space d => x i := by fun_prop
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem latPt_mem_lcube {s : ℝ} (hs : 0 ≤ s) (v : Zd d) : latPt s v ∈ lcube s v := fun i => by
  rw [HigherDimLFPP.DGZ.latPt_apply]; exact ⟨le_rfl, by nlinarith⟩

theorem abs_sub_latPt_le {s : ℝ} {v : Zd d} {x : Space d} (hx : x ∈ lcube s v) (i : Fin d) : |x i - latPt s v i| ≤ s := by
  rw [HigherDimLFPP.DGZ.latPt_apply, abs_le]
  have := hx i
  have h0 : s * v i ≤ s * (v i + 1) := this.1.trans this.2
  constructor <;> nlinarith

/-- Two points in a connected finite union of cubes of side `s` are joined by a chain with steps of size at most `2s` and at most `|F| + 1` steps. -/
theorem exists_cube_chain {F : Finset (Zd d)} {s : ℝ} (hs : 0 ≤ s) (hT : IsPreconnected (⋃ v ∈ F, lcube s v)) {x x' : Space d}
    (hx : x ∈ ⋃ v ∈ F, lcube s v) (hx' : x' ∈ ⋃ v ∈ F, lcube s v) :
    ∃ (n : ℕ) (z : ℕ → Space d), n ≤ F.card + 1 ∧ z 0 = x ∧ z n = x' ∧ (∀ a, z a ∈ ⋃ v ∈ F, lcube s v) ∧
      ∀ a i, |z a i - z (a + 1) i| ≤ 2 * s := by
  classical
  let G : SimpleGraph F := SimpleGraph.fromRel fun u v => (lcube s u.1 ∩ lcube s v.1).Nonempty
  obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hx
  obtain ⟨u', hu', hxu'⟩ := mem_iUnion₂.1 hx'
  have hreach : G.Reachable ⟨u, hu⟩ ⟨u', hu'⟩ := by
    by_contra hcon
    let A : Set (Space d) := ⋃ v ∈ {v : F | G.Reachable ⟨u, hu⟩ v}, lcube s v.1
    let B : Set (Space d) := ⋃ v ∈ {v : F | ¬ G.Reachable ⟨u, hu⟩ v}, lcube s v.1
    have hA : IsClosed A := (toFinite _).isClosed_biUnion fun v _ => isClosed_lcube s v.1
    have hB : IsClosed B := (toFinite _).isClosed_biUnion fun v _ => isClosed_lcube s v.1
    have hAB : (⋃ v ∈ F, lcube s v) ⊆ A ∪ B := fun y hy => by
      obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hy
      by_cases h : G.Reachable ⟨u, hu⟩ ⟨v, hv⟩
      · exact Or.inl (mem_iUnion₂.2 ⟨⟨v, hv⟩, h, hyv⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨⟨v, hv⟩, h, hyv⟩)
    obtain ⟨y, -, hyA, hyB⟩ := isPreconnected_closed_iff.1 hT A B hA hB hAB
      ⟨x, hx, mem_iUnion₂.2 ⟨⟨u, hu⟩, SimpleGraph.Reachable.refl _, hxu⟩⟩ ⟨x', hx', mem_iUnion₂.2 ⟨⟨u', hu'⟩, hcon, hxu'⟩⟩
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hyA
    obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 hyB
    refine hw (SimpleGraph.Reachable.trans hv ?_)
    by_cases hvw : v = w
    · rw [hvw]
    · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hvw, Or.inl ⟨y, hyv, hyw⟩⟩)
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hlen : p.length < F.card := by simpa using hp.length_lt
  have hcor : ∀ v : F, latPt s v.1 ∈ ⋃ v ∈ F, lcube s v := fun v => mem_iUnion₂.2 ⟨v.1, v.2, latPt_mem_lcube hs _⟩
  refine ⟨p.length + 2, fun a => if a = 0 then x else if a ≤ p.length + 1 then latPt s (p.getVert (a - 1)).1 else x', by omega,
    by simp, by simp, fun a => ?_, fun a i => ?_⟩
  · dsimp only
    split_ifs
    exacts [hx, hcor _, hx']
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp only [↓reduceIte, Nat.zero_add, one_ne_zero, (by omega : 1 ≤ p.length + 1), Nat.sub_self, SimpleGraph.Walk.getVert_zero]
      linarith [abs_sub_latPt_le hxu i]
    · rcases lt_trichotomy a (p.length + 1) with h | h | h
      · simp only [ha.ne', ↓reduceIte, h.le, Nat.add_eq_zero_iff, one_ne_zero, and_false, (by omega : a + 1 ≤ p.length + 1)]
        have hadj := p.adj_getVert_succ (i := a - 1) (by omega)
        rw [show a - 1 + 1 = a + 1 - 1 by omega] at hadj
        have key : ∀ v w : F, (lcube s v.1 ∩ lcube s w.1).Nonempty → |latPt s v.1 i - latPt s w.1 i| ≤ 2 * s := fun v w ⟨y, h1, h2⟩ => by
          have h3 := abs_sub_latPt_le h1 i
          have h4 := abs_sub_latPt_le h2 i
          rw [abs_sub_comm] at h3
          linarith [abs_sub_le (latPt s v.1 i) (y i) (latPt s w.1 i)]
        rcases ((SimpleGraph.fromRel_adj _ _ _).1 hadj).2 with h1 | h1
        · exact key _ _ h1
        · rw [abs_sub_comm]; exact key _ _ h1
      · subst h
        have e1 : ¬ p.length + 1 + 1 ≤ p.length + 1 := by omega
        beta_reduce
        rw [ite_eq_right (by omega : p.length + 1 ≠ 0), ite_eq_left le_rfl, ite_eq_right (by omega : p.length + 1 + 1 ≠ 0), ite_eq_right e1,
          Nat.add_sub_cancel, SimpleGraph.Walk.getVert_length, abs_sub_comm]
        linarith [abs_sub_latPt_le hxu' i]
      · have e1 : ¬ a ≤ p.length + 1 := by omega
        have e2 : ¬ a + 1 ≤ p.length + 1 := by omega
        beta_reduce
        rw [ite_eq_right ha.ne', ite_eq_right e1, ite_eq_right (by omega : a + 1 ≠ 0), ite_eq_right e2, sub_self, abs_zero]
        linarith

/-- The number of cubes of side `s ≤ 1` in a box. -/
theorem card_le_of_subset {F : Finset (Zd d)} {s R : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hR : 1 ≤ R) (hF : (⋃ v ∈ F, lcube s v) ⊆ cbox 0 R) :
    (F.card : ℝ) ≤ (3 * R / s) ^ d := by
  classical
  set m := ⌊R / s⌋₊ with hm
  have hRs : 1 ≤ R / s := (one_le_div hs).2 (hs1.trans hR)
  have h1 : F ⊆ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(m : ℤ)) m := fun v hv => by
    refine Fintype.mem_piFinset.2 fun i => ?_
    have h2 := hF (mem_iUnion₂.2 ⟨v, hv, latPt_mem_lcube hs.le v⟩) i
    rw [HigherDimLFPP.DGZ.latPt_apply, PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos hs] at h2
    have h3 : ((v i).natAbs : ℝ) ≤ R / s := by
      rw [le_div_iff₀ hs, Nat.cast_natAbs, Int.cast_abs]; linarith
    have h4 : (v i).natAbs ≤ m := Nat.le_floor h3
    rw [Finset.mem_Icc]; omega
  have h2 : F.card ≤ (2 * m + 1) ^ d := by
    refine (Finset.card_le_card h1).trans_eq ?_
    rw [Fintype.card_piFinset_const, Int.card_Icc]
    congr 1
    omega
  have h3 : (m : ℝ) ≤ R / s := Nat.floor_le (by positivity)
  calc (F.card : ℝ) ≤ (2 * m + 1) ^ d := by exact_mod_cast h2
    _ ≤ (3 * R / s) ^ d := pow_le_pow_left₀ (by positivity) (by rw [mul_div_assoc]; linarith) d

end NonposCharge.Proofs.Con
