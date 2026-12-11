import PositiveQMetric.Field.LFPP
import PositiveQMetric.S03.MeshLabels
import HigherDimLQGMetric.DGZ.LengthIn
import HigherDimLFPP.Upper.PathTree
import Mathlib.Tactic

/-!+# Weighted open routes for SV-07.9

Paper Lemma 7.3, (7.5), text lines 1579–1610.  The results below give the
finite-box, weighted version of free-site surgery and the charging inequality
for disjoint time intervals.  Labels are defined from the actual fine-field
LFPP edge costs.  These are local proof ingredients; they do not assert the
complete comparison of Lemma 7.3.
-/

noncomputable section

open MeasureTheory
open Set Relation
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox convex_obox mem_obox_self)
open HigherDimLQGMetric.DGZ

namespace PositiveQMetric

/-- Upper good labels in SV-07.9: every incident fine edge has its prescribed
cost bound, in the fixed cube of radius twice the mesh. -/
abbrev upperGoodSites {d : ℕ} (ξ : ℝ) (F : C(Space d, ℝ)) (r b : ℝ) : Set (Zd d) :=
  {z | () ∈ meshGood ξ (fun _ : Unit => F) r (b / r) univ z}

/-- Free surgery followed by loop erasure, retaining both the local box and
the polynomial bound on the number of sites. -/
theorem exists_short_open_chain {d : ℕ} {O : Set (Zd d)} {D R : ℕ}
    (hsmall : SmallClusters O D) {u v : Zd d}
    (hu : FreeSite O u) (hv : FreeSite O v) (huv : WithinInf (R : ℤ) u v) :
    ∃ l : List (Zd d), l.Nodup ∧ l.IsChain LAdj ∧ l.head? = some u ∧
      l.getLast? = some v ∧
      (∀ z ∈ l, z ∈ O ∧ WithinInf ((R + D + 1 : ℕ) : ℤ) z u) ∧
      l.length ≤ (2 * (R + D + 1) + 1) ^ d := by
  obtain ⟨l, hnd, hch, hlh, hll, hlen, hl⟩ := free_route_in_hull hsmall hu hv huv
  refine ⟨l, hnd, hch, hlh, hll, ?_, hlen⟩
  intro z hz
  obtain ⟨hzO, x, hx, hzx⟩ := hl z hz
  refine ⟨hzO, fun i => ?_⟩
  have hx' := hx i
  have hz' := hzx i
  have huv' := huv i
  simp only [Nat.cast_add, Nat.cast_one]
  rw [abs_le] at hz' huv' ⊢
  rcases le_total (u i) (v i) with h | h
  · rw [min_eq_left h, max_eq_right h] at hx'
    constructor <;> omega
  · rw [min_eq_right h, max_eq_left h] at hx'
    constructor <;> omega

/-- A fine edge becomes a full-field edge by multiplying by the maximum
coarse weight on its own constraint cube.  Joinedness is explicit, so the
real-valued path infimum is used only on a nonempty path class. -/
theorem full_edge_le_of_fine_edge {d : ℕ} {ξ r b h : ℝ}
    (hξ : 0 ≤ ξ) (hr : 0 < r) {F G : Space d → ℝ}
    (hF : Continuous F) (hG : Continuous G) {z z' : Zd d}
    (hzz' : LAdj z z')
    (hgood : z ∈ upperGoodSites ξ ⟨F, hF⟩ r b)
    (hcoarse : ∀ x ∈ obox (latPt r z) (2 * r), G x ≤ h) :
    lfppDistOn ξ (fun x => F x + G x) (obox (latPt r z) (2 * r))
      (latPt r z) (latPt r z') ≤ Real.exp (ξ * h) * b := by
  have hcmp := lfppDistOn_le_mul_of_exp_le (ζ := ξ)
    (V := obox (latPt r z) (2 * r)) (x := latPt r z) (y := latPt r z')
    (hF.add hG) hF (Real.exp_pos (ξ * h)).le
    (fun x hx => by
      change Real.exp (ξ * (F x + G x)) ≤ _
      rw [mul_add, Real.exp_add]
      calc
        Real.exp (ξ * F x) * Real.exp (ξ * G x)
            ≤ Real.exp (ξ * F x) * Real.exp (ξ * h) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcoarse x hx) hξ))
            (Real.exp_pos _).le
        _ = Real.exp (ξ * h) * Real.exp (ξ * F x) := mul_comm _ _)
  have hgood' : lfppDistOn ξ F (obox (latPt r z) (2 * r))
      (latPt r z) (latPt r z') ≤ b := by
    have hh := hgood
    simp only [upperGoodSites, meshGood, mem_ofPred_eq, mem_univ, not_true_eq_false,
      false_or, mul_div_cancel₀ b hr.ne'] at hh
    exact hh z' hzz'
  exact hcmp.trans (mul_le_mul_of_nonneg_left hgood' (Real.exp_pos _).le)

/-- Quantitative weighted free routing: each used fine edge is an actual
LFPP distance in its buffered cube, and all those cubes stay in the target
domain.  This gives the factor polynomial in the bad-component diameter. -/
theorem weighted_free_route {d : ℕ} {ξ r b h : ℝ}
    (hξ : 0 ≤ ξ) (hr : 0 < r) (hb : 0 ≤ b)
    {F G : Space d → ℝ} (hF : Continuous F) (hG : Continuous G)
    {Good : Set (Zd d)} {D R : ℕ} (hsmall : SmallClusters Good D)
    {u v : Zd d} (hu : FreeSite Good u)
    (hv : FreeSite Good v) (huv : WithinInf (R : ℤ) u v)
    (hgood : ∀ z : Zd d, WithinInf ((R + D + 1 : ℕ) : ℤ) z u →
      z ∈ Good → z ∈ upperGoodSites ξ ⟨F, hF⟩ r b)
    {V : Set (Space d)} (hV : Convex ℝ V)
    (hbuffer : ∀ z : Zd d, WithinInf ((R + D + 1 : ℕ) : ℤ) z u →
      obox (latPt r z) (2 * r) ⊆ V)
    (hcoarse : ∀ z : Zd d, WithinInf ((R + D + 1 : ℕ) : ℤ) z u →
      ∀ x ∈ obox (latPt r z) (2 * r), G x ≤ h) :
    lfppDistOn ξ (fun x => F x + G x) V (latPt r u) (latPt r v) ≤
      ((2 * (R + D + 1) + 1 : ℕ) : ℝ) ^ d * (Real.exp (ξ * h) * b) := by
  obtain ⟨l, hnd, hch, hlh, hll, hlS, hlen⟩ := exists_short_open_chain hsmall hu hv huv
  let S : Set (Zd d) := {z | z ∈ Good ∧
    WithinInf ((R + D + 1 : ℕ) : ℤ) z u}
  have hSV : ∀ z ∈ S, latPt r z ∈ V := fun z hz =>
    hbuffer z hz.2 (mem_obox_self _ (by positivity))
  have hstep : ∀ z ∈ S, ∀ z' ∈ S, LAdj z z' →
      lfppDistOn ξ (fun x => F x + G x) V (latPt r z) (latPt r z') ≤
        Real.exp (ξ * h) * b := by
    intro z hz z' hz' hzz'
    have hz'in : latPt r z' ∈ obox (latPt r z) (2 * r) := by
      intro i
      have he := abs_latPt_sub_le_of_withinInf hr.le (LAdj.withinInf hzz').symm i
      push_cast at he
      linarith
    exact (lfppDistOn_mono (hbuffer z hz.2)
      (PcwJoined.of_convex (convex_obox _ _)
        (mem_obox_self _ (by positivity)) hz'in)).trans
      (full_edge_le_of_fine_edge hξ hr hF hG hzz' (hgood z hz.2 hz.1) (hcoarse z hz.2))
  have hchain := lfppDistOn_le_mul_of_isChain (hF.add hG) hV hSV hstep
    l u v hch hlh hll hlS
  refine hchain.trans (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (Real.exp_pos _).le hb))
  rw [← Nat.cast_pow]
  exact_mod_cast (Nat.sub_le l.length 1).trans hlen

/-- A time piece pays its chord times any lower bound for the coarse
weight along that piece. Spatial revisits do not affect this estimate. -/
theorem weighted_piece_pays_chord {d : ℕ} {ξ q : ℝ} {H : Space d → ℝ}
    (hH : Continuous H) {γ : ℝ → Space d} {x y : Space d}
    (hγ : IsPcwC1Path γ x y) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hq : 0 ≤ q)
    (hweight : ∀ t ∈ Icc a b, q ≤ Real.exp (ξ * H (γ t))) :
    q * ‖γ b - γ a‖ ≤ ∫ t in a..b, lfppIntegrand ξ H γ t := by
  have hD := (intervalIntegrable_of_sub hγ.intervalIntegrable_deriv ha hab hb).norm
  have hI := intervalIntegrable_of_sub (hγ.intervalIntegrable_lfppIntegrand hH ξ) ha hab hb
  calc
    q * ‖γ b - γ a‖ ≤ q * ∫ t in a..b, ‖deriv γ t‖ :=
      mul_le_mul_of_nonneg_left (hγ.norm_sub_le_integral ha hab hb) hq
    _ = ∫ t in a..b, q * ‖deriv γ t‖ :=
      (intervalIntegral.integral_const_mul q _).symm
    _ ≤ _ := intervalIntegral.integral_mono_on hab (hD.const_mul q) hI
      (fun t ht => mul_le_mul_of_nonneg_right (hweight t ht) (norm_nonneg _))

/-- The charged intervals are time intervals. Their spatial images may
overlap arbitrarily; their coarse payments still sum to at most the
length of the original path. -/
theorem sum_coarse_time_charges_le {d : ℕ} {ξ r : ℝ} {H : Space d → ℝ}
    (hH : Continuous H) {γ : ℝ → Space d} {x y : Space d}
    (hγ : IsPcwC1Path γ x y) {ι : Type*} (s : Finset ι)
    (a b q : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hinterval : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (hdisj : Set.Pairwise (s : Set ι) fun i j =>
      Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (hchord : ∀ i ∈ s, r ≤ ‖γ (b i) - γ (a i)‖)
    (hweight : ∀ i ∈ s, ∀ t ∈ Icc (a i) (b i),
      q i ≤ Real.exp (ξ * H (γ t))) :
    ∑ i ∈ s, q i * r ≤ lfppLength ξ H γ := by
  calc
    ∑ i ∈ s, q i * r ≤ ∑ i ∈ s, ∫ t in a i..b i, lfppIntegrand ξ H γ t := by
      apply Finset.sum_le_sum
      intro i hi
      exact (mul_le_mul_of_nonneg_left (hchord i hi) (hq i hi)).trans
        (weighted_piece_pays_chord hH hγ (hinterval i hi).1 (hinterval i hi).2.1
          (hinterval i hi).2.2 (hq i hi) (hweight i hi))
    _ ≤ _ := (sum_integral_le_lfppLengthIn hH hγ s a b hinterval
      (fun _ _ _ _ => mem_univ _) hdisj).trans (lfppLengthIn_le_lfppLength hH hγ)

/-- Consecutive first-exit pieces have disjoint interiors, including the
last piece after the residual has been merged. -/
theorem cutting_interiors_pairwise_disjoint {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ → E} {a b r : ℝ} {n : ℕ} {c : ℕ → ℝ × ℝ}
    (hc : HigherDimLFPP.Upper.IsCutting γ a b r n c) :
    Set.Pairwise (Finset.range n : Set ℕ) fun i j =>
      Disjoint (Ioo (c i).1 (c i).2) (Ioo (c j).1 (c j).2) := by
  have hordered : ∀ j < n, ∀ i < j, (c i).2 ≤ (c j).1 := by
    intro j hj
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      by_cases hij : i = j
      · subst i
        exact (hc.consec j hj).le
      · have hij : i < j := by omega
        exact (ih (by omega) i hij).trans
          ((hc.mem j (by omega)).2.1.trans (hc.consec j hj).le)
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact Set.disjoint_left.mpr (fun t ht ht' =>
      (not_lt_of_ge (hordered j hj i h)) (ht'.1.trans ht.2))
  · exact Set.disjoint_left.mpr (fun t ht ht' =>
      (not_lt_of_ge (hordered i hi j h)) (ht.1.trans ht'.2))

/-- The first-exit discretization needed in SV-07.9 already exists in the
pinned library. This adapter adds the disjoint-time certificate consumed
by the weighted charging theorem. -/
theorem exists_completed_time_pieces {d : ℕ} {γ : ℝ → Space d} {x y : Space d}
    (hγ : IsPcwC1Path γ x y) {r : ℝ} (hr : 0 < r) (hsep : r ≤ ‖y - x‖) :
    ∃ n c, HigherDimLFPP.Upper.IsCutting γ 0 1 r n c ∧
      Set.Pairwise (Finset.range n : Set ℕ) fun i j =>
        Disjoint (Ioo (c i).1 (c i).2) (Ioo (c j).1 (c j).2) := by
  obtain ⟨n, c, hc⟩ := HigherDimLFPP.Upper.exists_isCutting
    hγ.continuousOn zero_le_one hr (by simpa only [hγ.source, hγ.target] using hsep)
  exact ⟨n, c, hc, cutting_interiors_pairwise_disjoint hc⟩

/-- Rounding followed by the hole lemma selects a free site within the
polynomial mesh neighborhood of a physical point. -/
theorem exists_free_site_near_physical {d : ℕ} (hd : 2 ≤ d)
    {Good : Set (Zd d)} {D : ℕ} (hs : SmallClusters Good D)
    {r : ℝ} (hr : 0 < r) (x : Space d) :
    ∃ z : Zd d, FreeSite Good z ∧
      ∀ i, |latPt r z i - x i| < ((D : ℝ) + 2) * r := by
  obtain ⟨z, hnear, hz⟩ := holeLemma d hd Good D hs (HigherDimLFPP.DGZ.roundLat r x)
  refine ⟨z, hz, fun i => ?_⟩
  have h₁ := abs_latPt_sub_le_of_withinInf hr.le hnear i
  have h₂ := HigherDimLFPP.DGZ.abs_latPt_roundLat_sub_lt hr x i
  have h₃ := abs_sub_le (latPt r z i) (latPt r (HigherDimLFPP.DGZ.roundLat r x) i) (x i)
  push_cast at h₁
  nlinarith

/-- Free sites chosen near consecutive first-exit vertices have a
uniform lattice-step bound, including the merged final piece. -/
theorem cutting_free_sites_step_bound {d : ℕ} {γ : ℝ → Space d}
    {r : ℝ} (hr : 0 < r) {D n : ℕ} {c : ℕ → ℝ × ℝ}
    (hc : HigherDimLFPP.Upper.IsCutting γ 0 1 r n c)
    (f : ℕ → Zd d)
    (hnear : ∀ i ≤ n, ∀ k, |latPt r (f i) k -
      (if i < n then γ (c i).1 else γ 1) k| < ((D : ℝ) + 2) * r) :
    ∀ i < n, WithinInf ((2 * D + 6 : ℕ) : ℤ) (f i) (f (i + 1)) := by
  intro i hi
  have he : (if i + 1 < n then γ (c (i + 1)).1 else γ 1) = γ (c i).2 := by
    by_cases hin : i + 1 < n
    · rw [ite_eq_left hin, hc.consec i hin]
    · rw [ite_eq_right hin]
      have hii : i = n - 1 := by omega
      rw [hii, hc.last]
  apply withinInf_of_abs_latPt_sub_le hr
  intro k
  have h₁ := hnear i hi.le k
  have h₂ := hnear (i + 1) hi k
  rw [ite_eq_left hi] at h₁
  rw [he] at h₂
  have hchord := (hc.chord i hi).2
  have hcoord : |γ (c i).2 k - γ (c i).1 k| ≤ 3 * r / 2 := by
    have h := HigherDimLFPP.DGZ.abs_apply_le_norm (γ (c i).2 - γ (c i).1) k
    change |γ (c i).2 k - γ (c i).1 k| ≤ ‖γ (c i).2 - γ (c i).1‖ at h
    exact h.trans hchord
  have h₃ := abs_sub_le (latPt r (f i) k) (γ (c i).1 k) (latPt r (f (i + 1)) k)
  have h₄ := abs_sub_le (γ (c i).1 k) (γ (c i).2 k) (latPt r (f (i + 1)) k)
  rw [abs_sub_comm (γ (c i).1 k) (γ (c i).2 k),
    abs_sub_comm (γ (c i).2 k) (latPt r (f (i + 1)) k)] at h₄
  push_cast
  nlinarith

/-- Select all intermediate free sites while retaining the two fine-only
endpoint choices. Choices occur only inside this pathwise existence
proof; they are never used as centers in a Gaussian estimate. -/
theorem exists_free_vertices_for_cutting {d : ℕ} (hd : 2 ≤ d)
    {Good : Set (Zd d)} {D : ℕ} (hs : SmallClusters Good D)
    {r : ℝ} (hr : 0 < r) {γ : ℝ → Space d} {x y : Space d}
    (hγ : IsPcwC1Path γ x y) {n : ℕ} {c : ℕ → ℝ × ℝ}
    (hc : HigherDimLFPP.Upper.IsCutting γ 0 1 r n c)
    {w₀ w₁ : Zd d} (hw₀ : FreeSite Good w₀) (hw₁ : FreeSite Good w₁)
    (hnear₀ : ∀ k, |latPt r w₀ k - x k| < ((D : ℝ) + 2) * r)
    (hnear₁ : ∀ k, |latPt r w₁ k - y k| < ((D : ℝ) + 2) * r) :
    ∃ f : ℕ → Zd d, f 0 = w₀ ∧ f n = w₁ ∧
      (∀ i ≤ n, FreeSite Good (f i)) ∧
      ∀ i ≤ n, ∀ k, |latPt r (f i) k -
        (if i < n then γ (c i).1 else γ 1) k| < ((D : ℝ) + 2) * r := by
  classical
  have hchoose : ∀ i : ℕ, ∃ z : Zd d, FreeSite Good z ∧
      ∀ k, |latPt r z k - (if i < n then γ (c i).1 else γ 1) k| < ((D : ℝ) + 2) * r :=
    fun i => exists_free_site_near_physical hd hs hr _
  choose g hg using hchoose
  let f : ℕ → Zd d := fun i => if i = 0 then w₀ else if i = n then w₁ else g i
  have hn0 : n ≠ 0 := Nat.ne_of_gt hc.pos
  refine ⟨f, by simp [f], by simp [f, hn0], ?_, ?_⟩
  · intro i hi
    by_cases hi0 : i = 0
    · simpa only [f, ite_eq_left hi0] using hw₀
    · by_cases hin : i = n
      · simpa only [f, ite_eq_right hi0, ite_eq_left hin] using hw₁
      · simpa only [f, ite_eq_right hi0, ite_eq_right hin] using (hg i).1
  · intro i hi k
    by_cases hi0 : i = 0
    · subst i
      simpa only [f, ite_true, ite_eq_left hc.pos, hc.first, hγ.source] using hnear₀ k
    · by_cases hin : i = n
      · subst i
        simpa only [f, ite_eq_right hn0, ite_true, lt_self_iff_false, ite_false,
          hγ.target] using hnear₁ k
      · simpa only [f, ite_eq_right hi0, ite_eq_right hin] using (hg i).2 k

/-- All edges in a local free route fit in the deterministic polynomial
neighborhood of its old time-piece anchor. -/
theorem local_route_edge_cube_subset {d : ℕ} {r : ℝ} (hr : 0 < r) {D : ℕ}
    {u z : Zd d} {a : Space d}
    (hnear : ∀ k, |latPt r u k - a k| < ((D : ℝ) + 2) * r)
    (hzu : WithinInf ((3 * D + 7 : ℕ) : ℤ) z u) :
    obox (latPt r z) (2 * r) ⊆ obox a ((4 * (D : ℝ) + 12) * r) := by
  intro w hw k
  have h₁ := abs_latPt_sub_le_of_withinInf hr.le hzu k
  have h₂ := hnear k
  have h₃ := hw k
  have h₄ := abs_sub_le (w k) (latPt r z k) (a k)
  have h₅ := abs_sub_le (latPt r z k) (latPt r u k) (a k)
  push_cast at h₁
  nlinarith

/-- Weighted replacement along a selected sequence of free sites.
The route existence and its polynomial cost are discharged by
`weighted_free_route`; each route is charged to a distinct time piece.
The two uncharged terms are the actual endpoint repair distances.

The remaining geometric construction for SV-07.9 must supply the sites,
the local edge buffers and the coarse oscillation hypotheses below.
No replacement-cost inequality is among the premises. -/
theorem selected_free_routes_cost_le {d : ℕ} {ξ r b O : ℝ}
    (hξ : 0 ≤ ξ) (hr : 0 < r) (hb : 0 ≤ b)
    {F G H : Space d → ℝ} (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    {Good : Set (Zd d)} {D R : ℕ} (hsmall : SmallClusters Good D)
    {V : Set (Space d)} (hV : Convex ℝ V)
    {γ : ℝ → Space d} {x y : Space d} (hγ : IsPcwC1Path γ x y)
    (hx : x ∈ V) (hy : y ∈ V) {n : ℕ} {c : ℕ → ℝ × ℝ}
    (hc : HigherDimLFPP.Upper.IsCutting γ 0 1 r n c)
    (f : ℕ → Zd d) (hfree : ∀ i ≤ n, FreeSite Good (f i))
    (hsite : ∀ i ≤ n, latPt r (f i) ∈ V)
    (hstep : ∀ i < n, WithinInf (R : ℤ) (f i) (f (i + 1)))
    (hgood : ∀ i < n, ∀ z : Zd d, WithinInf ((R + D + 1 : ℕ) : ℤ) z (f i) →
      z ∈ Good → z ∈ upperGoodSites ξ ⟨F, hF⟩ r b)
    (hbuffer : ∀ i < n, ∀ z : Zd d, WithinInf ((R + D + 1 : ℕ) : ℤ) z (f i) →
      obox (latPt r z) (2 * r) ⊆ V)
    (hcoarse : ∀ i < n, ∀ z : Zd d, WithinInf ((R + D + 1 : ℕ) : ℤ) z (f i) →
      ∀ w ∈ obox (latPt r z) (2 * r), G w ≤ H (γ (c i).1) + O)
    (hcharge : ∀ i < n, ∀ t ∈ Icc (c i).1 (c i).2,
      H (γ (c i).1) - O ≤ H (γ t)) :
    lfppDistOn ξ (fun z => F z + G z) V x y ≤
      (2 * ((2 * (R + D + 1) + 1 : ℕ) : ℝ) ^ d * b / r * Real.exp (2 * ξ * O)) *
        lfppLength ξ H γ +
      lfppDistOn ξ (fun z => F z + G z) V x (latPt r (f 0)) +
      lfppDistOn ξ (fun z => F z + G z) V (latPt r (f n)) y := by
  let factor : ℝ := 2 * ((2 * (R + D + 1) + 1 : ℕ) : ℝ) ^ d * b / r * Real.exp (2 * ξ * O)
  let q : ℕ → ℝ := fun i => Real.exp (ξ * (H (γ (c i).1) - O))
  have hfactor : 0 ≤ factor := by dsimp [factor]; positivity
  have hq : ∀ i, 0 ≤ q i := fun i => (Real.exp_pos _).le
  have hpayments : ∑ i ∈ Finset.range n, q i * (r / 2) ≤ lfppLength ξ H γ := by
    apply sum_coarse_time_charges_le hH hγ (Finset.range n)
      (fun i => (c i).1) (fun i => (c i).2) q (fun i hi => hq i)
      (fun i hi => hc.mem i (Finset.mem_range.mp hi))
      (cutting_interiors_pairwise_disjoint hc)
      (fun i hi => (hc.chord i (Finset.mem_range.mp hi)).1)
    intro i hi t ht
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (hcharge i (Finset.mem_range.mp hi) t ht) hξ)
  have hlocal : ∀ i < n,
      lfppDistOn ξ (fun z => F z + G z) V (latPt r (f i)) (latPt r (f (i + 1))) ≤
        factor * (q i * (r / 2)) := by
    intro i hi
    have hroute := weighted_free_route hξ hr hb hF hG hsmall
      (hfree i hi.le) (hfree (i + 1) hi) (hstep i hi)
      (hgood i hi) hV (hbuffer i hi) (hcoarse i hi)
    refine hroute.trans_eq ?_
    have he : Real.exp (2 * ξ * O) * Real.exp (ξ * (H (γ (c i).1) - O)) =
        Real.exp (ξ * (H (γ (c i).1) + O)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp [factor, q]
    calc
      ((2 * (R + D + 1) + 1 : ℕ) : ℝ) ^ d *
          (Real.exp (ξ * (H (γ (c i).1) + O)) * b) =
          ((2 * (R + D + 1) + 1 : ℕ) : ℝ) ^ d * b *
            (Real.exp (2 * ξ * O) * Real.exp (ξ * (H (γ (c i).1) - O))) := by
        rw [he]
        ring
      _ = _ := by field_simp
  have hchain := lfppDistOn_le_sum (ζ := ξ) (hF.add hG) (fun i => latPt r (f i)) (fun _ => V)
    (fun _ => Subset.rfl) n
    (fun i hi => PcwJoined.of_convex hV (hsite i hi.le) (hsite (i + 1) hi))
  have hmain : lfppDistOn ξ (fun z => F z + G z) V (latPt r (f 0)) (latPt r (f n)) ≤
      factor * lfppLength ξ H γ := by
    refine hchain.trans ((Finset.sum_le_sum (fun i hi => hlocal i (Finset.mem_range.mp hi))).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hpayments hfactor
  have hx0 := PcwJoined.of_convex hV hx (hsite 0 (Nat.zero_le n))
  have h0n := PcwJoined.of_convex hV (hsite 0 (Nat.zero_le n)) (hsite n le_rfl)
  have hny := PcwJoined.of_convex hV (hsite n le_rfl) hy
  have ht₁ := lfppDistOn_triangle (ζ := ξ) (φ := fun z => F z + G z) (hF.add hG) hx0 (h0n.trans hny)
  have ht₂ := lfppDistOn_triangle (ζ := ξ) (φ := fun z => F z + G z) (hF.add hG) h0n hny
  dsimp [factor] at hmain
  linarith

/-- SV-07.9: deterministic weighted replacement, with the actual
endpoint repair distances left unestimated for SV-07.10. The free
endpoint sites are fine-only choices supplied by that construction.
All intermediate free sites and all disjoint time charges are
constructed in this proof. -/
theorem replacement_cost_le {d : ℕ} (hd : 2 ≤ d) {ξ r b O : ℝ}
    (hξ : 0 ≤ ξ) (hr : 0 < r) (hb : 0 ≤ b)
    {F G H : Space d → ℝ} (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    {Good : Set (Zd d)} {D : ℕ} (hs : SmallClusters Good D)
    (hmesh : (4 * (D : ℝ) + 12) * r < (1 : ℝ) / 10)
    (hgood : ∀ z : Zd d, latPt r z ∈ obox (0 : Space d) 2 →
      z ∈ Good → z ∈ upperGoodSites ξ ⟨F, hF⟩ r b)
    (hosc : ∀ a ∈ obox (0 : Space d) (3 / 2),
      ∀ w ∈ obox a ((4 * (D : ℝ) + 12) * r),
        G w ≤ H a + O ∧ H a - O ≤ H w)
    {γ : ℝ → Space d} {x y : Space d} (hγ : IsPcwC1Path γ x y)
    (hpath : MapsTo γ (Icc 0 1) (obox (0 : Space d) (3 / 2)))
    (hsep : r ≤ ‖y - x‖) {w₀ w₁ : Zd d}
    (hw₀ : FreeSite Good w₀) (hw₁ : FreeSite Good w₁)
    (hnear₀ : ∀ k, |latPt r w₀ k - x k| < ((D : ℝ) + 2) * r)
    (hnear₁ : ∀ k, |latPt r w₁ k - y k| < ((D : ℝ) + 2) * r) :
    lfppDistOn ξ (fun z => F z + G z) (obox (0 : Space d) 2) x y ≤
      (2 * ((6 * D + 15 : ℕ) : ℝ) ^ d * b / r * Real.exp (2 * ξ * O)) *
        lfppLength ξ H γ +
      lfppDistOn ξ (fun z => F z + G z) (obox (0 : Space d) 2) x (latPt r w₀) +
      lfppDistOn ξ (fun z => F z + G z) (obox (0 : Space d) 2) (latPt r w₁) y := by
  obtain ⟨n, c, hc, -⟩ := exists_completed_time_pieces hγ hr hsep
  obtain ⟨f, hf₀, hf₁, hfree, hnear⟩ :=
    exists_free_vertices_for_cutting hd hs hr hγ hc hw₀ hw₁ hnear₀ hnear₁
  have hvertex : ∀ i ≤ n, (if i < n then γ (c i).1 else γ 1) ∈
      obox (0 : Space d) (3 / 2) := by
    intro i hi
    by_cases hin : i < n
    · rw [ite_eq_left hin]
      exact hpath ⟨(hc.mem i hin).1, (hc.mem i hin).2.1.trans (hc.mem i hin).2.2⟩
    · rw [ite_eq_right hin]
      exact hpath ⟨zero_le_one, le_rfl⟩
  have hneigh : ∀ a ∈ obox (0 : Space d) (3 / 2),
      obox a ((4 * (D : ℝ) + 12) * r) ⊆ obox (0 : Space d) 2 := by
    intro a ha w hw k
    have h₁ := ha k
    have h₂ := hw k
    have h₃ := abs_sub_le (w k) (a k) 0
    simp only [PiLp.zero_apply, sub_zero] at h₁ ⊢
    simp only [sub_zero] at h₃
    nlinarith
  have hsite : ∀ i ≤ n, latPt r (f i) ∈ obox (0 : Space d) 2 := by
    intro i hi
    apply hneigh _ (hvertex i hi)
    intro k
    have hn := hnear i hi k
    nlinarith [show (0 : ℝ) ≤ D from Nat.cast_nonneg D]
  have hanchor : ∀ i < n, γ (c i).1 ∈ obox (0 : Space d) (3 / 2) := by
    intro i hi
    simpa only [ite_eq_left hi] using hvertex i hi.le
  have hlocal : ∀ i < n, ∀ z : Zd d,
      WithinInf (((2 * D + 6) + D + 1 : ℕ) : ℤ) z (f i) →
      obox (latPt r z) (2 * r) ⊆ obox (γ (c i).1) ((4 * (D : ℝ) + 12) * r) := by
    intro i hi z hz
    apply local_route_edge_cube_subset hr
    · simpa only [ite_eq_left hi] using hnear i hi.le
    · simpa only [show (2 * D + 6) + D + 1 = 3 * D + 7 by omega] using hz
  have hbuffer : ∀ i < n, ∀ z : Zd d,
      WithinInf (((2 * D + 6) + D + 1 : ℕ) : ℤ) z (f i) →
      obox (latPt r z) (2 * r) ⊆ obox (0 : Space d) 2 :=
    fun i hi z hz => (hlocal i hi z hz).trans (hneigh _ (hanchor i hi))
  have hedge : ∀ i < n, ∀ z : Zd d,
      WithinInf (((2 * D + 6) + D + 1 : ℕ) : ℤ) z (f i) →
      z ∈ Good → z ∈ upperGoodSites ξ ⟨F, hF⟩ r b := by
    intro i hi z hz hzg
    exact hgood z (hbuffer i hi z hz (mem_obox_self _ (by positivity))) hzg
  have hcoarse : ∀ i < n, ∀ z : Zd d,
      WithinInf (((2 * D + 6) + D + 1 : ℕ) : ℤ) z (f i) →
      ∀ w ∈ obox (latPt r z) (2 * r), G w ≤ H (γ (c i).1) + O :=
    fun i hi z hz w hw => (hosc _ (hanchor i hi) w (hlocal i hi z hz hw)).1
  have hcharge : ∀ i < n, ∀ t ∈ Icc (c i).1 (c i).2,
      H (γ (c i).1) - O ≤ H (γ t) := by
    intro i hi t ht
    apply (hosc _ (hanchor i hi) (γ t) ?_).2
    intro k
    have h₁ := hc.ball i hi t ht
    have h₂ := (hc.chord i hi).2
    have h₃ := HigherDimLFPP.DGZ.abs_apply_le_norm (γ t - γ (c i).1) k
    change |γ t k - γ (c i).1 k| ≤ ‖γ t - γ (c i).1‖ at h₃
    nlinarith [show (0 : ℝ) ≤ D from Nat.cast_nonneg D]
  have hx : x ∈ obox (0 : Space d) 2 := by
    rw [← hγ.source]
    exact HigherDimLQGMetric.DGZ.obox_mono (by norm_num : (3 : ℝ) / 2 ≤ 2) (hpath ⟨le_rfl, zero_le_one⟩)
  have hy : y ∈ obox (0 : Space d) 2 := by
    rw [← hγ.target]
    exact HigherDimLQGMetric.DGZ.obox_mono (by norm_num : (3 : ℝ) / 2 ≤ 2) (hpath ⟨zero_le_one, le_rfl⟩)
  have h := selected_free_routes_cost_le hξ hr hb hF hG hH hs (convex_obox _ _) hγ hx hy hc
    f hfree hsite (cutting_free_sites_step_bound hr hc f hnear) hedge hbuffer hcoarse hcharge
  simpa only [hf₀, hf₁,
    show 2 * ((2 * D + 6) + D + 1) + 1 = 6 * D + 15 by omega] using h

end PositiveQMetric

#print axioms PositiveQMetric.weighted_free_route
#print axioms PositiveQMetric.sum_coarse_time_charges_le
#print axioms PositiveQMetric.exists_completed_time_pieces
#print axioms PositiveQMetric.replacement_cost_le
