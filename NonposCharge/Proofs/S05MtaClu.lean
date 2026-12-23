import NonposCharge.Proofs.S05MtaLab
import NonposCharge.Proofs.S05MtaNum

/-!
# Lemma 5.5 (`lem:Mtail`): the regions which determine the labels, and the box of the vertices near `Ω`

The range of the labels is `labRange d R`; only vertices in `bigBox d N k` can be bad.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd LAdj WithinInf IsClosedCluster)
open scoped NNReal ENNReal unitInterval

namespace NonposCharge.Proofs.S05Mta

open S04Edg

variable {d : ℕ}

/-! ### Geometry -/

/-- The radius of the noise which determines the labels, in units of `2^{-k}`. -/
def qLab (d : ℕ) (R : ℝ) : ℝ := qRad d R + Real.sqrt d * meshL d + 2 * ellZero d

def labBox (R : ℝ) (t : ℝ≥0) (k : ℕ) (z : Zd d) : Set (ℝ × Space d) :=
  noiseBox {vtx k z} (qLab d R * (2 : ℝ) ^ (-(k : ℝ))) ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(k : ℝ)))

def labIdx (k : ℕ) (z : Zd d) : Set (ℕ × Zd d) := {p | (p.1 = k ∧ ∀ i, |p.2 i - z i| ≤ 1) ∨ (p.1 = k + 1 ∧ ∀ i, |p.2 i - 2 * z i| ≤ 4)}

theorem child_near (z : Zd d) (i : Fin d) : |child z i - 2 * z i| ≤ 1 := by
  unfold child; split_ifs <;> simp

theorem edgeBox_sub {R : ℝ} {t : ℝ≥0} {k k' : ℕ} (hk : k ≤ k') {n : Zd d} {z : Space d} {q a : ℝ} (ha : ‖vtx k' n - z‖ ≤ a)
    (hq : a + qRad d R * (2 : ℝ) ^ (-(k' : ℝ)) ≤ q) : edgeBox R t k' n ⊆ noiseBox {z} q ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(k : ℝ))) := by
  rintro p ⟨⟨h1, h2⟩, u, hu, b, hb, hub⟩
  rw [mem_singleton_iff] at hu
  subst hu
  rw [mem_closedBall_zero_iff] at hb
  refine ⟨⟨h1, h2.trans (scale_le (by exact_mod_cast hk))⟩, z, rfl, p.2 - z, ?_, add_sub_cancel z p.2⟩
  rw [mem_closedBall_zero_iff]
  have e : p.2 - z = (vtx k' n - z) + b := by rw [← hub]; exact add_sub_right_comm _ b z
  rw [e]
  linarith [norm_add_le (vtx k' n - z) b]

theorem norm_near (hd : 3 ≤ d) (k : ℕ) {z n : Zd d} (h : ∀ i, |n i - child z i| ≤ 2) :
    ‖vtx (k + 1) n - vtx k z‖ ≤ (Real.sqrt d * meshL d + 2 * ellZero d) * (2 : ℝ) ^ (-(k : ℝ)) := by
  have h1 := norm_le_of_mem_cbox_S04Aco (x := vtx (k + 1) (child z)) (w := vtx (k + 1) n) (s := meshL d * (2 : ℝ) ^ (-(k : ℝ))) ((near_iff hd k n (child z)).2 h)
  have h2 := norm_vtx_child hd k z
  have h3 := norm_sub_le_norm_sub_add_norm_sub (vtx (k + 1) n) (vtx (k + 1) (child z)) (vtx k z)
  linarith

theorem qRad_nonneg (hd : 3 ≤ d) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ qRad d R :=
  add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (rOne_pos hd).le) hR

theorem covers_lab (hd : 3 ≤ d) (D : DepthParam d) {R : ℝ} (hR : 0 ≤ R) (t : ℝ≥0) (k : ℕ) (z : Zd d) :
    Covers D R t (labBox R t k z) (labIdx k z) k z ∧ (k + 1, child z) ∈ labIdx k z ∧
      ∀ n : Zd d, (∀ i, |n i - child z i| ≤ 2) → Covers D R t (labBox R t k z) (labIdx k z) (k + 1) n := by
  have hs := scale_pos (-(k : ℝ))
  have hQ := qRad_nonneg hd hR
  have hL := meshL_large hd
  have h24 := twentyFour_le hd
  have hd0 := Real.sqrt_nonneg (d : ℝ)
  have h0 : 0 ≤ Real.sqrt d * meshL d := by positivity
  refine ⟨fun _ => ⟨edgeBox_sub le_rfl (a := 0) (by rw [sub_self, norm_zero]) ?_, fun n' hn' => Or.inl ⟨rfl, hn'⟩⟩, Or.inr ⟨rfl, fun i => ?_⟩, fun n hn _ =>
    ⟨edgeBox_sub (Nat.le_succ k) (norm_near hd k hn) ?_, fun n' hn' => Or.inr ⟨rfl, fun i => ?_⟩⟩⟩
  · rw [zero_add]
    exact mul_le_mul_of_nonneg_right (by rw [qLab]; linarith) hs.le
  · exact (child_near z i).trans (by norm_num)
  · have h1 : qRad d R * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤ qRad d R * (2 : ℝ) ^ (-(k : ℝ)) :=
      mul_le_mul_of_nonneg_left (scale_le (by exact_mod_cast Nat.le_succ k)) hQ
    rw [qLab]; linarith
  · have h1 := hn' i
    have h2 := hn i
    have h3 := child_near z i
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The range of the labels. -/
def labRange (d : ℕ) (R : ℝ) : ℝ := 4 + 2 * qLab d R

theorem qLab_nonneg (hd : 3 ≤ d) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ qLab d R := by
  have := qRad_nonneg hd hR
  have hL := meshL_large hd
  have h24 := twentyFour_le hd
  have : 0 ≤ Real.sqrt d * meshL d := by positivity
  unfold qLab; linarith

theorem disjoint_labBox (hd : 3 ≤ d) (R : ℝ) (t : ℝ≥0) (k : ℕ) (x y : Zd d) (h : ∃ i, labRange d R < |(x i : ℝ) - y i|) :
    Disjoint (labBox R t k x) (labBox R t k y) := by
  obtain ⟨i, hi⟩ := h
  refine disjoint_left.2 fun p h1 h2 => ?_
  have hs := scale_pos (-(k : ℝ))
  have key : ∀ z : Zd d, p ∈ labBox R t k z → |p.2 i - vtx k z i| ≤ qLab d R * (2 : ℝ) ^ (-(k : ℝ)) := by
    rintro z ⟨-, u, hu, b, hb, hub⟩
    rw [mem_singleton_iff] at hu
    subst hu
    rw [mem_closedBall_zero_iff] at hb
    rw [← hub]
    refine le_trans (le_of_eq ?_) ((HigherDimLFPP.DGZ.abs_apply_le_norm b i).trans hb)
    change |vtx k z i + b i - vtx k z i| = _
    rw [add_sub_cancel_left]
  have h3 := key x h1
  have h4 := key y h2
  have h5 : |vtx k x i - vtx k y i| ≤ 2 * (qLab d R * (2 : ℝ) ^ (-(k : ℝ))) := by
    rw [abs_le] at *
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hL := meshL_large hd
  rw [vtx_sub_apply, abs_mul, abs_of_pos (by positivity)] at h5
  have h6 := mul_le_mul_of_nonneg_right hL (mul_nonneg hs.le (abs_nonneg ((x i : ℝ) - y i)))
  have h7 := mul_lt_mul_of_pos_left hi hs
  unfold labRange at h7
  nlinarith

theorem disjoint_labIdx (hd : 3 ≤ d) {R : ℝ} (hR : 0 ≤ R) (k : ℕ) (x y : Zd d) (h : ∃ i, labRange d R < |(x i : ℝ) - y i|) :
    Disjoint (labIdx k x) (labIdx k y) := by
  obtain ⟨i, hi⟩ := h
  have h4 : (4 : ℝ) < |(x i : ℝ) - y i| := by have := qLab_nonneg hd hR; unfold labRange at hi; linarith
  have h5 : (4 : ℤ) < |x i - y i| := by exact_mod_cast h4
  refine disjoint_left.2 fun p h1 h2 => ?_
  rw [lt_abs] at h5
  rcases h1 with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases h2 with ⟨e2, h2⟩ | ⟨e2, h2⟩
  · have a1 := abs_le.1 (h1 i); have a2 := abs_le.1 (h2 i); omega
  · omega
  · omega
  · have a1 := abs_le.1 (h1 i); have a2 := abs_le.1 (h2 i); omega

theorem exists_geo_bound (G : Geometry d) : ∃ N : ℕ, ∀ x ∈ G.domPlus, ∀ i, |x i| ≤ N := by
  obtain ⟨r, hr⟩ := G.isBounded_dom.subset_closedBall 0
  refine ⟨⌈r⌉₊ + 4, fun x ⟨y, hy, hxy⟩ i => ?_⟩
  have h1 := (HigherDimLFPP.DGZ.abs_apply_le_norm y i).trans (mem_closedBall_zero_iff.1 (hr hy))
  have h2 := hxy i
  have h3 := Nat.le_ceil r
  have h4 := abs_sub_abs_le_abs_sub (x i) (y i)
  push_cast; linarith

theorem dom_sub_domPlus (G : Geometry d) : G.dom ⊆ G.domPlus := fun x hx => ⟨x, hx, fun i => by simp⟩

/-- The box of the vertices which are used at level `k`. -/
def bigBox (d N k : ℕ) : Finset (Zd d) := Finset.Icc (fun i => (0 : Zd d) i - (((N + 2) * 2 ^ k : ℕ) : ℤ)) (fun i => (0 : Zd d) i + ((N + 2) * 2 ^ k : ℕ))

theorem mem_bigBox {N k : ℕ} {z : Zd d} (h : ∀ i, |(z i : ℝ)| ≤ (N + 2) * 2 ^ k) : z ∈ bigBox d N k := by
  refine mem_ball_iff.2 fun i => ?_
  have h1 := h i
  rw [Pi.zero_apply, sub_zero]
  exact_mod_cast h1

theorem two_rpow_neg_mul (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ)) * 2 ^ k = 1 := by
  rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]

/-- `a 2^{-k} |z| ≤ N` with `a ≥ 1` gives `|z| ≤ N 2^k`. -/
theorem le_of_scale {a r N : ℝ} (ha : 1 ≤ a) (hr : 0 ≤ r) {k : ℕ} (h : a * (2 : ℝ) ^ (-(k : ℝ)) * r ≤ N) : r ≤ N * 2 ^ k := by
  have hs := scale_pos (-(k : ℝ))
  have h1 : (2 : ℝ) ^ (-(k : ℝ)) * r ≤ N := by nlinarith [mul_nonneg hs.le hr]
  calc r = (2 : ℝ) ^ (-(k : ℝ)) * 2 ^ k * r := by rw [two_rpow_neg_mul, one_mul]
    _ = (2 : ℝ) ^ (-(k : ℝ)) * r * 2 ^ k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem vtx_bound (hd : 3 ≤ d) {G : Geometry d} {N : ℕ} (hN : ∀ x ∈ G.domPlus, ∀ i, |x i| ≤ N) {k : ℕ} {z : Zd d} (hz : vtx k z ∈ G.dom) (i : Fin d) :
    |(z i : ℝ)| ≤ N * 2 ^ k := by
  have h1 := hN _ (dom_sub_domPlus G hz) i
  have hs := scale_pos (-(k : ℝ))
  have hL := meshL_large hd
  rw [vtx, HigherDimLFPP.DGZ.latPt_apply, abs_mul, abs_of_pos (by positivity)] at h1
  exact le_of_scale hL (abs_nonneg _) h1

theorem card_bigBox (d N k : ℕ) : ((bigBox d N k).card : ℝ) ≤ (2 * N + 5) ^ d * Real.exp (d * Real.log 2 * k) := by
  rw [bigBox, card_ball]
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have h2 : Real.exp (d * Real.log 2 * k) = (2 ^ k) ^ d := by
    rw [show (d : ℝ) * Real.log 2 * k = ((k * d : ℕ) : ℝ) * Real.log 2 by push_cast; ring, Real.exp_nat_mul, Real.exp_log two_pos, pow_mul]
  rw [h2, ← mul_pow]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) d

/-- Vertices which are not good or not nice are in the box. -/
theorem bad_mem_bigBox (hd : 3 ≤ d) {L : LabelData d} {G : Geometry d} (hL : L.dom = G.dom) {N : ℕ} (hN : ∀ x ∈ G.domPlus, ∀ i, |x i| ≤ N) {k : ℕ} {z : Zd d}
    (h : z ∉ L.good k ∨ z ∉ L.nice k) : z ∈ bigBox d N k := by
  have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hgood : ∀ {k : ℕ} {z : Zd d}, z ∉ L.good k → vtx k z ∈ G.dom := fun {k z} h => by
    by_contra hc
    exact h fun h' => absurd (hL ▸ h') hc
  have h1 : ∀ {z : Zd d}, vtx k z ∈ G.dom → z ∈ bigBox d N k := fun hz =>
    mem_bigBox fun i => (vtx_bound hd hN hz i).trans (by nlinarith)
  by_cases hg : z ∈ L.good k
  · have hn := h.resolve_left (not_not.2 hg)
    by_cases hz : vtx k z ∈ G.dom
    · exact h1 hz
    · have h2 : ∃ n' : Zd d, (∀ i, |n' i - child z i| ≤ 2) ∧ n' ∉ L.good (k + 1) := by
        by_contra hc
        push Not at hc
        exact hn ⟨hg, fun _ => ⟨fun h' => absurd (hL ▸ h') hz, fun n' hn' => hc n' ((near_iff hd k n' _).1 hn')⟩⟩
      obtain ⟨n', hn', hb⟩ := h2
      refine mem_bigBox fun i => ?_
      have h3 := vtx_bound hd hN (hgood hb) i
      have h4 := child_near z i
      have h5 := hn' i
      have h6 : |2 * z i| ≤ |n' i| + 3 := by
        have a := abs_le.1 h4; have b := abs_le.1 h5
        rw [abs_le]; constructor <;> [have := neg_abs_le (n' i); have := le_abs_self (n' i)] <;> omega
      have h7 : 2 * |(z i : ℝ)| ≤ |(n' i : ℝ)| + 3 := by
        rw [abs_mul, abs_two] at h6; exact_mod_cast h6
      rw [pow_succ] at h3
      nlinarith
  · exact h1 (hgood hg)

end NonposCharge.Proofs.S05Mta
