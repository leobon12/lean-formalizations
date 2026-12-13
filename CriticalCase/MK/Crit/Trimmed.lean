import CriticalCase.MK.Crit.Defs
import MinkowskiContent.Positivity.FreeCore
import MinkowskiContent.Boundary.Chain
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # TT-1: the trimmed-tree covering inequality (7.4) (packet P-MK-TT-1)

Source: MK = `source/minkowski-content-2026-11-24.pdf`, §7.1, l. 863–893 (graph nodes `MK:eq7.4` and its steps
`#vertex-map`, `#trimmed-core`, `#dfs-cover`, `#finite-generation-cover`, `#compactness-limit`).

**Headline** `cubeExcess_le_trimmed` (deterministic, radius `2ε`; the paper's `4ε` follows by monotonicity):

`N_{2ε}(C; D^{3C}) − 1 ≤ (2^{d+1}/ε) Σ_v L_v 1{H_v ≥ ε}`, `C = cube a 1`, `L_v = skelLen`, `H_v = chainHtInf`.

**Route** (a discrete form of the paper's "trimmed core + depth-first cover"; no finite generation, no compactness):
* the metric tree: vertex `(n, k)` of depth `dep n k` = sum of the lengths `L` of its strict ancestors, the edges below a
  vertex `q` occupying the depth interval `(dep q, dep q + L_q]`;
* *vertex map* (`internal_cpt_par_le`, `internal_cpt_le`): corners of a parent and a child are `D^{3C}`-within `L_parent`;
  along the nested chain of a point `x ∈ C` the corners converge to `x`, so `D^{3C}(corner(v_n), x) ≤ Δ − dep(v_n)` for every
  upper bound `Δ` of the depths along the chain;
* *levels*: cut the depth axis at the levels `j ε/2`; the centres are the root and, for every level, the vertices whose
  parent edge crosses the level and below which the tree still reaches `ε/2 + ε` deeper (`crossSet`). A point `x` whose
  chain reaches depth `Δ > 2ε` is within `2ε` of the vertex crossing the level in `[Δ − 2ε, Δ − 3ε/2)` (`exists_center`);
* *trimmed core count* (`band_step`, `count_crossSet_mul_le`, `tsum_count_crossSet_le`): the crossing vertices of one level
  form an antichain, and each owns, along a chain below it, an `ε/2`-long piece of the band of that level inside edges whose
  upper vertex has `H ≥ ε` (the trimmed core). Summing the bands, `#centres − 1 ≤ (2/ε) · 2^d Σ_{H_v ≥ ε} L_v`.

Graph nodes (`planning/graph/MK/DEPGRAPH.md`) and their Lean declarations:
* `MK:eq7.4` — `cubeExcess_le_trimmed`;
* `MK:eq7.4#vertex-map` — `Trimmed.internal_cpt_par_le`, `Trimmed.cpt_tendsto`, `Trimmed.internal_cpt_le`;
* `MK:eq7.4#trimmed-core` — `Trimmed.band_step`, `Trimmed.tsum_gB_band_le` (heavy edges, total length `2^d Σ`);
* `MK:eq7.4#dfs-cover` — `Trimmed.count_crossSet_mul_le`, `Trimmed.tsum_count_crossSet_le` (centres `≤ 1 + 2ℓ/ε`);
* `MK:eq7.4#finite-generation-cover` — `Trimmed.exists_cover`, `Trimmed.corner_cover` (radius `2ε`);
* `MK:eq7.4#compactness-limit` — `Trimmed.cubeCount_le_of_corner_covers` (proved; the route above does not need it, since
  the vertex map reaches every point of `C` directly).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube openCube internalCoverNum)

variable {d : ℕ}

namespace Trimmed

/-! ## Index arithmetic of the dyadic tree -/

/-- Index of the parent of a vertex. -/
def par (k : Fin d → ℕ) : Fin d → ℕ := fun i => k i / 2

/-- Index of the child `e` of a vertex (the indexing of `chainHt`). -/
def ch (k : Fin d → ℕ) (e : Fin d → Fin 2) : Fin d → ℕ := fun i => 2 * k i + e i

/-- Index of the generation-`n` ancestor of the generation-`m` vertex `k`. -/
def anc (m n : ℕ) (k : Fin d → ℕ) : Fin d → ℕ := fun i => k i / 2 ^ (m - n)

/-- The last binary digits of `k` (which child of its parent it is). -/
def dig (k : Fin d → ℕ) : Fin d → Fin 2 := fun i => ⟨k i % 2, Nat.mod_lt _ two_pos⟩

theorem par_ch (k : Fin d → ℕ) (e : Fin d → Fin 2) : par (ch k e) = k := by
  funext i; simp only [par, ch]; have := (e i).isLt; omega

theorem ch_par (k : Fin d → ℕ) : ch (par k) (dig k) = k := by
  funext i; simp only [par, ch, dig]; omega

theorem anc_self (n : ℕ) (k : Fin d → ℕ) : anc n n k = k := by
  funext i; simp [anc]

theorem anc_succ {m n : ℕ} (h : n ≤ m) (k : Fin d → ℕ) : anc (m + 1) n k = anc m n (par k) := by
  funext i
  simp only [anc, par, Nat.div_div_eq_div_mul]
  rw [show m + 1 - n = (m - n) + 1 by omega, pow_succ']

theorem anc_succ_self (n : ℕ) (k : Fin d → ℕ) : anc (n + 1) n k = par k := by
  rw [anc_succ le_rfl, anc_self]

theorem anc_trans {m p n : ℕ} (hnp : n ≤ p) (hpm : p ≤ m) (k : Fin d → ℕ) :
    anc m n k = anc p n (anc m p k) := by
  funext i
  simp only [anc, Nat.div_div_eq_div_mul, ← pow_add]
  rw [show m - p + (p - n) = m - n by omega]

theorem ch_mem_gen {n : ℕ} {k : Fin d → ℕ} (hk : k ∈ Scale.gen d 2 n) (e : Fin d → Fin 2) :
    ch k e ∈ Scale.gen d 2 (n + 1) := by
  rw [Scale.mem_gen] at hk ⊢
  intro i
  have h1 := hk i
  have h2 := (e i).isLt
  simp only [ch, pow_succ]
  omega

theorem par_mem_gen {n : ℕ} {k : Fin d → ℕ} (hk : k ∈ Scale.gen d 2 (n + 1)) : par k ∈ Scale.gen d 2 n := by
  rw [Scale.mem_gen] at hk ⊢
  intro i
  have h1 := hk i
  simp only [par]
  rw [pow_succ] at h1
  omega

/-! ## Depths in the metric tree -/

variable (D : ContMetric d) (a : Fin d → ℝ)

/-- Edge length `L_v` as a real number. -/
def len (n : ℕ) (k : Fin d → ℕ) : ℝ := (skelLen D a n k).toReal

/-- Depth of a vertex in the metric tree: the sum of the lengths of its strict ancestors. -/
def dep (n : ℕ) (k : Fin d → ℕ) : ℝ := ∑ m ∈ Finset.range n, len D a m (anc n m k)

theorem len_nonneg (n : ℕ) (k : Fin d → ℕ) : 0 ≤ len D a n k := ENNReal.toReal_nonneg

theorem dep_zero (k : Fin d → ℕ) : dep D a 0 k = 0 := by simp [dep]

theorem dep_succ (n : ℕ) (k : Fin d → ℕ) : dep D a (n + 1) k = dep D a n (par k) + len D a n (par k) := by
  unfold dep
  rw [Finset.sum_range_succ, anc_succ_self]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [anc_succ (Nat.le_of_lt (Finset.mem_range.1 hm))]

theorem dep_ch (n : ℕ) (k : Fin d → ℕ) (e : Fin d → Fin 2) :
    dep D a (n + 1) (ch k e) = dep D a n k + len D a n k := by
  rw [dep_succ, par_ch]

theorem dep_anc_le {n : ℕ} (m : ℕ) (hnm : n ≤ m) : ∀ k, dep D a n (anc m n k) ≤ dep D a m k := by
  induction m, hnm using Nat.le_induction with
  | base => intro k; rw [anc_self]
  | succ m hnm ih =>
    intro k
    rw [anc_succ hnm, dep_succ]
    exact (ih (par k)).trans (le_add_of_nonneg_right (len_nonneg D a _ _))

/-! ## Subtrees and edges -/

/-- The descendants-or-self of a vertex. -/
def Sub (w : ℕ × (Fin d → ℕ)) : Set (ℕ × (Fin d → ℕ)) := {u | w.1 ≤ u.1 ∧ anc u.1 w.1 u.2 = w.2}

/-- The lower vertex of an edge `(q, e)` (from `q` to its child `e`). -/
def childV (η : (ℕ × (Fin d → ℕ)) × (Fin d → Fin 2)) : ℕ × (Fin d → ℕ) := (η.1.1 + 1, ch η.1.2 η.2)

/-- The edges whose lower vertex lies below-or-at `w`. -/
def E (w : ℕ × (Fin d → ℕ)) : Set ((ℕ × (Fin d → ℕ)) × (Fin d → Fin 2)) := {η | childV η ∈ Sub w}

theorem self_mem_Sub (w : ℕ × (Fin d → ℕ)) : w ∈ Sub w := ⟨le_rfl, anc_self _ _⟩

theorem Sub_ch_subset (n : ℕ) (k : Fin d → ℕ) (e : Fin d → Fin 2) :
    Sub ((n + 1, ch k e) : ℕ × (Fin d → ℕ)) ⊆ Sub (n, k) := by
  rintro ⟨m, u⟩ ⟨h1, h2⟩
  simp only at h1 h2
  refine ⟨by simp only; omega, ?_⟩
  simp only
  rw [anc_trans (Nat.le_succ n) h1, h2, anc_succ_self, par_ch]

theorem ch_mem_Sub (n : ℕ) (k : Fin d → ℕ) (e : Fin d → Fin 2) :
    ((n + 1, ch k e) : ℕ × (Fin d → ℕ)) ∈ Sub (n, k) :=
  Sub_ch_subset n k e (self_mem_Sub _)

theorem not_mem_Sub_of_lt {u w : ℕ × (Fin d → ℕ)} (h : u.1 < w.1) : u ∉ Sub w := fun hu => by
  have := hu.1; omega

/-! ## Heights -/

theorem chainHt_le_inf (N n : ℕ) (k : Fin d → ℕ) : chainHt D a N n k ≤ chainHtInf D a n k :=
  le_iSup (fun N => chainHt D a N n k) N

theorem skelLen_le_chainHt (N n : ℕ) (k : Fin d → ℕ) : skelLen D a n k ≤ chainHt D a N n k := by
  cases N with
  | zero => exact le_rfl
  | succ N => exact le_self_add

theorem add_chainHt_le_inf (N n : ℕ) (k : Fin d → ℕ) (e : Fin d → Fin 2) :
    skelLen D a n k + chainHt D a N (n + 1) (ch k e) ≤ chainHtInf D a n k :=
  le_trans (add_le_add le_rfl (le_iSup (fun e => chainHt D a N (n + 1) (ch k e)) e)) (chainHt_le_inf D a (N + 1) n k)

/-- The heavy vertices `{v : H_v ≥ ε}` (the vertices whose edges meet the trimmed core). -/
def heavy (ε : ℝ) : Set (ℕ × (Fin d → ℕ)) :=
  {p | p.2 ∈ Scale.gen d 2 p.1 ∧ ENNReal.ofReal ε ≤ chainHtInf D a p.1 p.2}

/-- The part of the band `B` (a set of depths) inside the edge `η`, counted if its upper vertex is heavy. -/
def gB (ε : ℝ) (B : Set ℝ) (η : (ℕ × (Fin d → ℕ)) × (Fin d → Fin 2)) : ℝ≥0∞ :=
  (heavy D a ε).indicator (fun q => volume (Ioc (dep D a q.1 q.2) (dep D a q.1 q.2 + len D a q.1 q.2) ∩ B)) η.1

/-! ## Sums of indicators -/

theorem tsum_indicator_add_le {X : Type*} (g : X → ℝ≥0∞) {S₁ S₂ S : Set X} (hd : Disjoint S₁ S₂)
    (hs : S₁ ∪ S₂ ⊆ S) : ∑' x, S₁.indicator g x + ∑' x, S₂.indicator g x ≤ ∑' x, S.indicator g x := by
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  calc S₁.indicator g x + S₂.indicator g x = (S₁ ∪ S₂).indicator g x := by
        rw [indicator_union_of_disjoint hd]
    _ ≤ S.indicator g x := indicator_le_indicator_of_subset hs (fun _ => zero_le) x

theorem tsum_indicator_singleton {X : Type*} (g : X → ℝ≥0∞) (x₀ : X) :
    ∑' x, ({x₀} : Set X).indicator g x = g x₀ := by
  rw [tsum_eq_single x₀ (fun x hx => indicator_of_notMem (by simpa using hx) _), indicator_of_mem (mem_singleton x₀)]

/-! ## The band lemma: a chain below an edge covers a band inside heavy edges -/

/-- The first edge of a chain: `(dep q, dep q + r − ε] ∩ B` splits into the edge `(q, e)` (counted only if it is in the
trimmed core) and the rest, measured from the child. -/
theorem band_first {ε : ℝ} (B : Set ℝ) {N n : ℕ}
    {k : Fin d → ℕ} {e : Fin d → Fin 2} {r : ℝ} (hk : k ∈ Scale.gen d 2 n)
    (hr : ENNReal.ofReal r ≤ skelLen D a n k + chainHt D a N (n + 1) (ch k e)) :
    volume (Ioc (dep D a n k) (dep D a n k + r - ε) ∩ B) ≤ gB D a ε B ((n, k), e) +
      volume (Ioc (dep D a (n + 1) (ch k e)) (dep D a (n + 1) (ch k e) + (r - len D a n k) - ε) ∩ B) := by
  rw [dep_ch]
  set δ := dep D a n k
  set l := len D a n k
  have hsplit : Ioc δ (δ + r - ε) ∩ B ⊆ (Ioc δ (δ + r - ε) ∩ Ioc δ (δ + l) ∩ B) ∪
      (Ioc (δ + l) (δ + l + (r - l) - ε) ∩ B) := by
    rintro t ⟨⟨ht1, ht2⟩, htB⟩
    by_cases htl : t ≤ δ + l
    · exact Or.inl ⟨⟨⟨ht1, ht2⟩, ht1, htl⟩, htB⟩
    · exact Or.inr ⟨⟨lt_of_not_ge htl, by linarith⟩, htB⟩
  refine (measure_mono hsplit).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
  by_cases hrε : r ≤ ε
  · rw [Ioc_eq_empty (not_lt.2 (by linarith)), empty_inter, empty_inter, measure_empty]
    exact zero_le
  · have hheavy : ((n, k) : ℕ × (Fin d → ℕ)) ∈ heavy D a ε := by
      refine ⟨hk, ?_⟩
      calc ENNReal.ofReal ε ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (le_of_not_ge hrε)
        _ ≤ _ := hr
        _ ≤ chainHtInf D a n k := add_chainHt_le_inf D a N n k e
    rw [gB, indicator_of_mem hheavy]
    exact measure_mono (inter_subset_inter_left _ inter_subset_right)

theorem band_step (hfin : ∀ n k, k ∈ Scale.gen d 2 n → skelLen D a n k ≠ ⊤) {ε : ℝ} (hε : 0 ≤ ε) (B : Set ℝ) :
    ∀ (N n : ℕ) (k : Fin d → ℕ) (e : Fin d → Fin 2) (r : ℝ), k ∈ Scale.gen d 2 n →
      ENNReal.ofReal r ≤ skelLen D a n k + chainHt D a N (n + 1) (ch k e) →
      volume (Ioc (dep D a n k) (dep D a n k + r - ε) ∩ B) ≤
        ∑' η, (E ((n + 1, ch k e) : ℕ × (Fin d → ℕ))).indicator (gB D a ε B) η := by
  intro N
  induction N with
  | zero =>
    intro n k e r hk hr
    set c := ch k e
    have hc : c ∈ Scale.gen d 2 (n + 1) := ch_mem_gen hk e
    refine (band_first D a B hk hr).trans ?_
    have hsecond : volume (Ioc (dep D a (n + 1) c) (dep D a (n + 1) c + (r - len D a n k) - ε) ∩ B) ≤
        gB D a ε B ((n + 1, c), 0) := by
      set r' := r - len D a n k
      by_cases hrε : r' ≤ ε
      · rw [Ioc_eq_empty (not_lt.2 (by linarith)), empty_inter, measure_empty]
        exact zero_le
      · have hr' : ENNReal.ofReal r' ≤ skelLen D a (n + 1) c := by
          rw [ENNReal.ofReal_sub _ (len_nonneg D a n k), len, ENNReal.ofReal_toReal (hfin n k hk)]
          exact tsub_le_iff_left.2 hr
        have hheavy : ((n + 1, c) : ℕ × (Fin d → ℕ)) ∈ heavy D a ε := by
          refine ⟨hc, ?_⟩
          calc ENNReal.ofReal ε ≤ ENNReal.ofReal r' := ENNReal.ofReal_le_ofReal (le_of_not_ge hrε)
            _ ≤ skelLen D a (n + 1) c := hr'
            _ ≤ chainHtInf D a (n + 1) c := chainHt_le_inf D a 0 (n + 1) c
        have hle : r' ≤ len D a (n + 1) c := by
          rw [len, ← ENNReal.ofReal_le_iff_le_toReal (hfin _ _ hc)]
          exact hr'
        rw [gB, indicator_of_mem hheavy]
        refine measure_mono (inter_subset_inter_left _ (Ioc_subset_Ioc le_rfl ?_))
        show dep D a (n + 1) c + r' - ε ≤ dep D a (n + 1) c + len D a (n + 1) c
        linarith
    refine (add_le_add le_rfl hsecond).trans ?_
    rw [← tsum_indicator_singleton (gB D a ε B) ((n, k), e),
      ← tsum_indicator_singleton (gB D a ε B) ((n + 1, c), 0)]
    refine tsum_indicator_add_le _ ?_ ?_
    · rw [disjoint_singleton]
      intro h
      have := congrArg (fun η => η.1.1) h
      simp at this
    · rintro η (h | h) <;> rw [mem_singleton_iff] at h <;> subst h
      · exact self_mem_Sub _
      · exact ch_mem_Sub (n + 1) c 0
  | succ N ih =>
    intro n k e r hk hr
    set c := ch k e
    have hc : c ∈ Scale.gen d 2 (n + 1) := ch_mem_gen hk e
    refine (band_first D a B hk hr).trans ?_
    obtain ⟨e', he'⟩ := Finite.exists_max fun e' => chainHt D a N (n + 1 + 1) (ch c e')
    have hr' : ENNReal.ofReal (r - len D a n k) ≤ skelLen D a (n + 1) c + chainHt D a N (n + 1 + 1) (ch c e') := by
      rw [ENNReal.ofReal_sub _ (len_nonneg D a n k), len, ENNReal.ofReal_toReal (hfin n k hk)]
      refine tsub_le_iff_left.2 (hr.trans (add_le_add le_rfl (add_le_add le_rfl (iSup_le he'))))
    refine (add_le_add le_rfl (ih (n + 1) c e' (r - len D a n k) hc hr')).trans ?_
    rw [← tsum_indicator_singleton (gB D a ε B) ((n, k), e)]
    refine tsum_indicator_add_le _ ?_ ?_
    · rw [disjoint_singleton_left]
      intro h
      exact not_mem_Sub_of_lt (by simp [childV]) h
    · rintro η (h | h)
      · rw [mem_singleton_iff] at h; subst h; exact self_mem_Sub _
      · exact Sub_ch_subset (n + 1) c e' h

/-! ## Levels and crossing vertices -/

/-- The level `j ε/2` of the depth axis. -/
def lev (ε : ℝ) (j : ℕ) : ℝ := j * (ε / 2)

/-- The band of depths `[j ε/2, (j+1) ε/2)`. -/
def band (ε : ℝ) (j : ℕ) : Set ℝ := Ico (lev ε j) (lev ε j + ε / 2)

/-- The vertices whose parent edge crosses the level `j ε/2` and below which the tree reaches `3ε/2` past the level. -/
def crossSet (ε : ℝ) (j : ℕ) : Set (ℕ × (Fin d → ℕ)) :=
  {w | ∃ n k, w = (n + 1, k) ∧ k ∈ Scale.gen d 2 (n + 1) ∧ dep D a n (par k) < lev ε j ∧
    lev ε j ≤ dep D a (n + 1) k ∧ ∃ N, ENNReal.ofReal (lev ε j + ε / 2 + ε - dep D a n (par k)) ≤
      skelLen D a n (par k) + chainHt D a N (n + 1) k}

theorem band_crossSet (hfin : ∀ n k, k ∈ Scale.gen d 2 n → skelLen D a n k ≠ ⊤) {ε : ℝ} (hε : 0 < ε) {j : ℕ}
    {w : ℕ × (Fin d → ℕ)} (hw : w ∈ crossSet D a ε j) :
    ENNReal.ofReal (ε / 2) ≤ ∑' η, (E w).indicator (gB D a ε (band ε j)) η := by
  obtain ⟨n, k, rfl, hk, h1, h2, N, hN⟩ := hw
  have hq := par_mem_gen hk
  have h := band_step D a hfin hε.le (band ε j) N n (par k) (dig k) (lev ε j + ε / 2 + ε - dep D a n (par k)) hq
    (by rwa [ch_par])
  rw [ch_par] at h
  calc ENNReal.ofReal (ε / 2) = volume (band ε j) := by rw [band, Real.volume_Ico]; congr 1; ring
    _ ≤ volume (Ioc (dep D a n (par k)) (dep D a n (par k) + (lev ε j + ε / 2 + ε - dep D a n (par k)) - ε) ∩
          band ε j) := by
        refine measure_mono fun t ht => ⟨⟨lt_of_lt_of_le h1 ht.1, ?_⟩, ht⟩
        have := ht.2
        linarith
    _ ≤ _ := h

theorem crossSet_eq_of_mem {ε : ℝ} {j : ℕ} {w₁ w₂ : ℕ × (Fin d → ℕ)} (h₁ : w₁ ∈ crossSet D a ε j)
    (h₂ : w₂ ∈ crossSet D a ε j) (hle : w₁.1 ≤ w₂.1) {u : ℕ × (Fin d → ℕ)} (hu₁ : u ∈ Sub w₁)
    (hu₂ : u ∈ Sub w₂) : w₁ = w₂ := by
  obtain ⟨n₁, k₁, rfl, hk₁, h1₁, h2₁, -⟩ := h₁
  obtain ⟨n₂, k₂, rfl, hk₂, h1₂, h2₂, -⟩ := h₂
  obtain ⟨hl1, ha1⟩ := hu₁
  obtain ⟨hl2, ha2⟩ := hu₂
  simp only at hl1 ha1 hl2 ha2 hle
  have hsub : anc (n₂ + 1) (n₁ + 1) k₂ = k₁ := by
    rw [← ha2, ← anc_trans hle hl2]; exact ha1
  rcases Nat.lt_or_ge n₁ n₂ with hlt | hge
  · exfalso
    have : dep D a (n₁ + 1) k₁ ≤ dep D a n₂ (par k₂) := by
      rw [← hsub, anc_succ (by omega : n₁ + 1 ≤ n₂)]
      exact dep_anc_le D a n₂ (by omega) (par k₂)
    linarith
  · have : n₁ = n₂ := by omega
    subst this
    rw [anc_self] at hsub
    rw [hsub]

theorem crossSet_subsingleton {ε : ℝ} (j : ℕ) (η : (ℕ × (Fin d → ℕ)) × (Fin d → Fin 2)) :
    {w | w ∈ crossSet D a ε j ∧ η ∈ E w}.Subsingleton := by
  rintro w₁ ⟨h₁, he₁⟩ w₂ ⟨h₂, he₂⟩
  rcases le_total w₁.1 w₂.1 with h | h
  · exact crossSet_eq_of_mem D a h₁ h₂ h he₁ he₂
  · exact (crossSet_eq_of_mem D a h₂ h₁ h he₂ he₁).symm

theorem count_crossSet_mul_le (hfin : ∀ n k, k ∈ Scale.gen d 2 n → skelLen D a n k ≠ ⊤) {ε : ℝ} (hε : 0 < ε)
    (j : ℕ) : Measure.count (crossSet D a ε j) * ENNReal.ofReal (ε / 2) ≤ ∑' η, gB D a ε (band ε j) η := by
  rw [Measure.count_apply (Set.to_countable _).measurableSet, ← ENNReal.tsum_set_const,
    tsum_subtype (crossSet D a ε j) (fun _ => ENNReal.ofReal (ε / 2))]
  calc ∑' w, (crossSet D a ε j).indicator (fun _ => ENNReal.ofReal (ε / 2)) w
      ≤ ∑' w, (crossSet D a ε j).indicator
          (fun w => ∑' η, (E w).indicator (gB D a ε (band ε j)) η) w := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        by_cases hw : w ∈ crossSet D a ε j
        · rw [indicator_of_mem hw, indicator_of_mem hw]; exact band_crossSet D a hfin hε hw
        · rw [indicator_of_notMem hw, indicator_of_notMem hw]
    _ = ∑' w, ∑' η, {w | w ∈ crossSet D a ε j ∧ η ∈ E w}.indicator
          (fun _ => gB D a ε (band ε j) η) w := by
        refine tsum_congr fun w => ?_
        by_cases hw : w ∈ crossSet D a ε j
        · rw [indicator_of_mem hw]
          refine tsum_congr fun η => ?_
          by_cases he : η ∈ E w
          · rw [indicator_of_mem he, indicator_of_mem (show w ∈ {w | w ∈ crossSet D a ε j ∧ η ∈ E w} from ⟨hw, he⟩)]
          · rw [indicator_of_notMem he, indicator_of_notMem (fun h => he h.2)]
        · rw [indicator_of_notMem hw]
          symm
          refine ENNReal.tsum_eq_zero.2 fun η => indicator_of_notMem (fun h => hw h.1) _
    _ = ∑' η, ∑' w, {w | w ∈ crossSet D a ε j ∧ η ∈ E w}.indicator
          (fun _ => gB D a ε (band ε j) η) w := ENNReal.tsum_comm
    _ ≤ ∑' η, gB D a ε (band ε j) η := by
        refine ENNReal.tsum_le_tsum fun η => ?_
        rw [← tsum_subtype, ENNReal.tsum_set_const]
        calc ({w | w ∈ crossSet D a ε j ∧ η ∈ E w}.encard : ℝ≥0∞) * gB D a ε (band ε j) η
            ≤ 1 * gB D a ε (band ε j) η := by
              gcongr
              exact_mod_cast Set.encard_le_one_iff_subsingleton.2 (crossSet_subsingleton D a j η)
          _ = gB D a ε (band ε j) η := one_mul _

theorem disjoint_band {ε : ℝ} (hε : 0 < ε) {i j : ℕ} (hij : i ≠ j) : Disjoint (band ε i) (band ε j) := by
  rw [Set.disjoint_left]
  rintro t ⟨hi1, hi2⟩ ⟨hj1, hj2⟩
  simp only [lev] at hi1 hi2 hj1 hj2
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    nlinarith

theorem tsum_gB_band_le (hfin : ∀ n k, k ∈ Scale.gen d 2 n → skelLen D a n k ≠ ⊤) {ε : ℝ} (hε : 0 < ε)
    (η : (ℕ × (Fin d → ℕ)) × (Fin d → Fin 2)) :
    ∑' j, gB D a ε (band ε j) η ≤ (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) η.1 := by
  by_cases h : η.1 ∈ heavy D a ε
  · simp only [gB, indicator_of_mem h]
    set J := Ioc (dep D a η.1.1 η.1.2) (dep D a η.1.1 η.1.2 + len D a η.1.1 η.1.2)
    calc ∑' j, volume (J ∩ band ε j) = volume (⋃ j, J ∩ band ε j) := by
          refine (measure_iUnion (fun i j hij => ?_) (fun j => measurableSet_Ioc.inter measurableSet_Ico)).symm
          exact (disjoint_band hε hij).mono inter_subset_right inter_subset_right
      _ ≤ volume J := measure_mono (iUnion_subset fun j => inter_subset_left)
      _ = skelLen D a η.1.1 η.1.2 := by
          rw [Real.volume_Ioc, add_sub_cancel_left, len, ENNReal.ofReal_toReal (hfin _ _ h.1)]
  · simp [gB, indicator_of_notMem h]

theorem tsum_count_crossSet_le (hfin : ∀ n k, k ∈ Scale.gen d 2 n → skelLen D a n k ≠ ⊤) {ε : ℝ}
    (hε : 0 < ε) :
    (∑' j, Measure.count (crossSet D a ε j)) * ENNReal.ofReal (ε / 2) ≤
      2 ^ d * ∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p := by
  rw [← ENNReal.tsum_mul_right]
  calc ∑' j, Measure.count (crossSet D a ε j) * ENNReal.ofReal (ε / 2)
      ≤ ∑' j, ∑' η, gB D a ε (band ε j) η := ENNReal.tsum_le_tsum fun j => count_crossSet_mul_le D a hfin hε j
    _ = ∑' η, ∑' j, gB D a ε (band ε j) η := ENNReal.tsum_comm
    _ ≤ ∑' η : (ℕ × (Fin d → ℕ)) × (Fin d → Fin 2),
          (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) η.1 :=
        ENNReal.tsum_le_tsum fun η => tsum_gB_band_le D a hfin hε η
    _ = 2 ^ d * ∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p := by
        rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
        refine tsum_congr fun p => ?_
        rw [tsum_fintype]
        show ∑ _b : Fin d → Fin 2, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ## The vertex map: corners -/

/-- The corner of the dyadic vertex `(n, k)` of `cube a 1`. -/
def cpt (n : ℕ) (k : Fin d → ℕ) : Rd d := Scale.cornerPt (Scale.subCorner a 1 2 n k)

variable {a} in
theorem cpt_mem_cube {n : ℕ} {k : Fin d → ℕ} (hk : k ∈ Scale.gen d 2 n) : cpt a n k ∈ cube a 1 :=
  Scale.subcube_subset zero_le_one hk (Scale.cornerPt_mem (by positivity))

variable {a} in
theorem cpt_mem_triple {n : ℕ} {k : Fin d → ℕ} (hk : k ∈ Scale.gen d 2 n) : cpt a n k ∈ tripleCube a 1 :=
  Scale.cube_subset_tripleCube one_pos (cpt_mem_cube hk)

theorem cornerPt_mem_frontier (hd : 0 < d) (b : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Scale.cornerPt b ∈ frontier (cube b t) := by
  rw [Positivity.frontier_cube_eq]
  exact ⟨Scale.cornerPt_mem ht, fun h => lt_irrefl _ (h ⟨0, hd⟩).1⟩

theorem subCorner_child (n : ℕ) (k : Fin d → ℕ) : Scale.subCorner a 1 2 (n + 1) k =
    Scale.subCorner (Scale.subCorner a 1 2 n (par k)) (1 / (2 : ℝ) ^ n) 2 1 (fun i => k i % 2) := by
  funext i
  simp only [Scale.subCorner, par, Nat.cast_ofNat, pow_one]
  have h : (k i : ℝ) = 2 * ((k i / 2 : ℕ) : ℝ) + ((k i % 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (k i) 2).symm
  rw [h]
  field_simp
  ring

/-- **Vertex map** (`MK:eq7.4#vertex-map`, first half): the corners of a vertex and of its child are `D^{3C}`-within the
edge length `L` of the vertex (both lie in its skeleton `S_v`, and `3C_v ⊆ 3C`). -/
theorem internal_cpt_par_le {n : ℕ} {k : Fin d → ℕ} (hk : k ∈ Scale.gen d 2 (n + 1)) :
    D.internal (tripleCube a 1) (cpt a n (par k)) (cpt a (n + 1) k) ≤ skelLen D a n (par k) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : cpt a (n + 1) k = cpt a n (par k) := by
      unfold cpt; congr 1; exact Subsingleton.elim _ _
    rw [this, D.internal_self (cpt_mem_triple (par_mem_gen hk))]
    exact zero_le
  · have hpk := par_mem_gen hk
    have hsub : tripleCube (Scale.subCorner a 1 2 n (par k)) (1 / (2 : ℝ) ^ n) ⊆ tripleCube a 1 := by
      have := Scale.tripleCube_subcube_subset (a := a) (s := 1) zero_le_one (m := 2) two_pos hpk
      rwa [Nat.cast_ofNat] at this
    have ht : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n / ((2 : ℕ) : ℝ) ^ 1 := by positivity
    refine (D.internal_anti hsub _ _).trans (Scale.internal_le_diamIn D _ ?_ ?_)
    · refine mem_iUnion₂.2 ⟨0, Scale.mem_gen.2 fun i => by norm_num, ?_⟩
      have h0 : Scale.subCorner (Scale.subCorner a 1 2 n (par k)) (1 / (2 : ℝ) ^ n) 2 1 0 =
          Scale.subCorner a 1 2 n (par k) := by
        funext i; simp [Scale.subCorner]
      rw [h0]
      exact cornerPt_mem_frontier hd _ ht
    · refine mem_iUnion₂.2 ⟨fun i => k i % 2, Scale.mem_gen.2 fun i => by simp; omega, ?_⟩
      show Scale.cornerPt (Scale.subCorner a 1 2 (n + 1) k) ∈ _
      rw [subCorner_child]
      exact cornerPt_mem_frontier hd _ ht

/-! ## The nested chain of a point -/

/-- The index of the generation-`n` dyadic cube of `cube a 1` containing `x` (MinkowskiContent's `Boundary.idx`). -/
def kx (x : Rd d) (n : ℕ) : Fin d → ℕ := Boundary.idx a 1 n x

/-- The depth of the generation-`n` vertex on the chain of `x`. -/
def dx (x : Rd d) (n : ℕ) : ℝ := dep D a n (kx a x n)

variable {a} in
theorem kx_mem_gen (x : Rd d) (n : ℕ) : kx a x n ∈ Scale.gen d 2 n := by
  have h := Boundary.idx_mem_subIdx a 1 n x
  rw [Boundary.mem_subIdx] at h
  exact Scale.mem_gen.2 fun i => (h i).2 (by simp)

variable {a} in
theorem kx_zero (x : Rd d) : kx a x 0 = 0 := by
  funext i; simp [kx, Boundary.idx]

variable {a} in
theorem par_kx {x : Rd d} (hx : x ∈ cube a 1) (n : ℕ) : par (kx a x (n + 1)) = kx a x n :=
  Boundary.idx_succ_div (a := a) (ℓ := 1) zero_le_one (fun i => hx i) n

theorem kx_eq_ch {x : Rd d} (hx : x ∈ cube a 1) (n : ℕ) : kx a x (n + 1) = ch (kx a x n) (dig (kx a x (n + 1))) := by
  conv_lhs => rw [← ch_par (kx a x (n + 1))]
  rw [par_kx hx]

theorem dx_zero (x : Rd d) : dx D a x 0 = 0 := dep_zero D a _

theorem dx_succ {x : Rd d} (hx : x ∈ cube a 1) (n : ℕ) :
    dx D a x (n + 1) = dx D a x n + len D a n (kx a x n) := by
  rw [dx, dep_succ, par_kx hx]; rfl

theorem dx_mono {x : Rd d} (hx : x ∈ cube a 1) : Monotone (dx D a x) :=
  monotone_nat_of_le_succ fun n => by rw [dx_succ D a hx]; exact le_add_of_nonneg_right (len_nonneg D a _ _)

theorem cpt_tendsto {x : Rd d} (hx : x ∈ cube a 1) : Tendsto (fun n => cpt a n (kx a x n)) atTop (𝓝 x) := by
  have h := Boundary.tendsto_rpt_subCorner_idx (a := a) (ℓ := 1) zero_le_one (fun i => hx i)
  refine h.congr fun n => ?_
  show Boundary.rpt (Boundary.subCorner a 1 n (Boundary.idx a 1 n x)) = Scale.cornerPt (Scale.subCorner a 1 2 n _)
  congr 1
  funext i
  simp only [Boundary.subCorner, Scale.subCorner, Pi.one_apply, Nat.cast_ofNat, kx]
  ring

/-- Corner chaining along the chain of `x`. -/
theorem internal_cpt_chain (hfin : ∀ n k, k ∈ Scale.gen d 2 n → skelLen D a n k ≠ ⊤) {x : Rd d}
    (hx : x ∈ cube a 1) {n : ℕ} (m : ℕ) (hnm : n ≤ m) :
    D.internal (tripleCube a 1) (cpt a n (kx a x n)) (cpt a m (kx a x m)) ≤
      ENNReal.ofReal (dx D a x m - dx D a x n) := by
  induction m, hnm using Nat.le_induction with
  | base => rw [D.internal_self (cpt_mem_triple (kx_mem_gen (a := a) x n))]; exact zero_le
  | succ m hnm ih =>
    have h1 := internal_cpt_par_le D a (kx_mem_gen (a := a) x (m + 1))
    rw [par_kx hx] at h1
    calc D.internal (tripleCube a 1) (cpt a n (kx a x n)) (cpt a (m + 1) (kx a x (m + 1)))
        ≤ D.internal (tripleCube a 1) (cpt a n (kx a x n)) (cpt a m (kx a x m)) +
            D.internal (tripleCube a 1) (cpt a m (kx a x m)) (cpt a (m + 1) (kx a x (m + 1))) :=
          D.internal_triangle _ _ _ _
      _ ≤ ENNReal.ofReal (dx D a x m - dx D a x n) + skelLen D a m (kx a x m) := add_le_add ih h1
      _ = ENNReal.ofReal (dx D a x (m + 1) - dx D a x n) := by
          rw [← ENNReal.ofReal_toReal (hfin _ _ (kx_mem_gen x m)), ← ENNReal.ofReal_add
            (by linarith [dx_mono D a hx hnm]) ENNReal.toReal_nonneg, dx_succ D a hx, len]
          congr 1; ring

/-- **Vertex map** (`MK:eq7.4#vertex-map`, second half): along the chain of `x` the corners converge to `x`, and the
chaining bound passes to the limit: `D^{3C}(corner(v_n), x) ≤ Δ − dep(v_n)` for every bound `Δ` of the chain depths. -/
theorem internal_cpt_le (hD : D.IsLength) (hfin : ∀ n k, k ∈ Scale.gen d 2 n → skelLen D a n k ≠ ⊤) {x : Rd d}
    (hx : x ∈ cube a 1) (n : ℕ) {Δ : ℝ} (hΔ : ∀ m, dx D a x m ≤ Δ) :
    D.internal (tripleCube a 1) (cpt a n (kx a x n)) x ≤ ENNReal.ofReal (Δ - dx D a x n) := by
  have hp := cpt_mem_triple (a := a) (kx_mem_gen (a := a) x n)
  have hx3 : x ∈ tripleCube a 1 := Scale.cube_subset_tripleCube one_pos hx
  have hcont := D.continuousOn_internal hD (Scale.isOpen_tripleCube a 1)
  have h1 : Tendsto (fun m => (cpt a n (kx a x n), cpt a m (kx a x m))) atTop
      (𝓝[tripleCube a 1 ×ˢ tripleCube a 1] (cpt a n (kx a x n), x)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds (cpt_tendsto a hx),
      Eventually.of_forall fun m => ⟨hp, cpt_mem_triple (kx_mem_gen (a := a) x m)⟩⟩
  have hlim := (hcont _ ⟨hp, hx3⟩).tendsto.comp h1
  refine le_of_tendsto hlim (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
  exact (internal_cpt_chain D a hfin hx m hm).trans (ENNReal.ofReal_le_ofReal (by linarith [hΔ m]))

/-- Chain sums are bounded by the chain heights. -/
theorem ofReal_dx_sub_le (hfin : ∀ n k, k ∈ Scale.gen d 2 n → skelLen D a n k ≠ ⊤) {x : Rd d} (hx : x ∈ cube a 1) :
    ∀ N i, ENNReal.ofReal (dx D a x (i + N + 1) - dx D a x i) ≤ chainHt D a N i (kx a x i) := by
  intro N
  induction N with
  | zero =>
    intro i
    rw [dx_succ D a hx, add_sub_cancel_left, len, ENNReal.ofReal_toReal (hfin _ _ (kx_mem_gen x i))]
    exact le_rfl
  | succ N ih =>
    intro i
    have h := ih (i + 1)
    have hmono := dx_mono D a hx (show i + 1 ≤ i + 1 + N + 1 by omega)
    calc ENNReal.ofReal (dx D a x (i + (N + 1) + 1) - dx D a x i)
        = ENNReal.ofReal (len D a i (kx a x i)) +
            ENNReal.ofReal (dx D a x (i + 1 + N + 1) - dx D a x (i + 1)) := by
          rw [← ENNReal.ofReal_add (len_nonneg D a _ _) (by linarith), dx_succ D a hx i,
            show i + (N + 1) + 1 = i + 1 + N + 1 by omega]
          congr 1; ring
      _ ≤ skelLen D a i (kx a x i) + chainHt D a N (i + 1) (kx a x (i + 1)) := by
          rw [len, ENNReal.ofReal_toReal (hfin _ _ (kx_mem_gen x i))]
          exact add_le_add le_rfl h
      _ ≤ chainHt D a (N + 1) i (kx a x i) := by
          refine add_le_add le_rfl ?_
          rw [kx_eq_ch a hx i]
          exact le_iSup (fun e => chainHt D a N (i + 1) (ch (kx a x i) e)) _

/-! ## Assembly -/

variable {a} in
/-- If all the vertices of the chain of `x` below generation `m` are heavy, the depth at `m` is at most the sum. -/
theorem ofReal_dx_le_of_heavy (hfin : ∀ n k, k ∈ Scale.gen d 2 n → skelLen D a n k ≠ ⊤) {ε : ℝ} {x : Rd d}
    (hx : x ∈ cube a 1) (m : ℕ) (hm : ∀ i < m, ((i, kx a x i) : ℕ × (Fin d → ℕ)) ∈ heavy D a ε) :
    ENNReal.ofReal (dx D a x m) ≤ ∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p := by
  have hsum : dx D a x m = ∑ i ∈ Finset.range m, len D a i (kx a x i) := by
    induction m with
    | zero => simp [dx_zero]
    | succ m ihm => rw [dx_succ D a hx, ihm (fun i hi => hm i (by omega)), Finset.sum_range_succ]
  rw [hsum, ENNReal.ofReal_sum_of_nonneg (fun i _ => len_nonneg D a _ _)]
  have hinj : Set.InjOn (fun i : ℕ => ((i, kx a x i) : ℕ × (Fin d → ℕ))) (Finset.range m : Set ℕ) :=
    fun i _ j _ h => congrArg Prod.fst h
  calc ∑ i ∈ Finset.range m, ENNReal.ofReal (len D a i (kx a x i))
      = ∑ i ∈ Finset.range m, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) (i, kx a x i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [indicator_of_mem (hm i (Finset.mem_range.1 hi)), len,
          ENNReal.ofReal_toReal (hfin _ _ (kx_mem_gen x i))]
    _ = ∑ p ∈ (Finset.range m).image (fun i : ℕ => ((i, kx a x i) : ℕ × (Fin d → ℕ))),
          (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p := (Finset.sum_image hinj).symm
    _ ≤ _ := ENNReal.sum_le_tsum _

variable {a} in
/-- The chain depths of every point are bounded (when the trimmed sum is finite). -/
theorem dx_le (hfin : ∀ n k, k ∈ Scale.gen d 2 n → skelLen D a n k ≠ ⊤) {ε : ℝ} (hε : 0 < ε)
    (htop : ∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p ≠ ⊤) {x : Rd d}
    (hx : x ∈ cube a 1) (m : ℕ) :
    dx D a x m ≤ (∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p).toReal + ε := by
  set S := ∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p
  have hle : ∀ m, (∀ i < m, ((i, kx a x i) : ℕ × (Fin d → ℕ)) ∈ heavy D a ε) → dx D a x m ≤ S.toReal :=
    fun m hm => (ENNReal.ofReal_le_iff_le_toReal htop).1 (ofReal_dx_le_of_heavy D hfin hx m hm)
  by_cases hex : ∃ i, ((i, kx a x i) : ℕ × (Fin d → ℕ)) ∉ heavy D a ε
  · classical
    set i₀ := Nat.find hex
    have hi₀ : ((i₀, kx a x i₀) : ℕ × (Fin d → ℕ)) ∉ heavy D a ε := Nat.find_spec hex
    have hlt : chainHtInf D a i₀ (kx a x i₀) < ENNReal.ofReal ε := by
      by_contra h
      exact hi₀ ⟨kx_mem_gen x i₀, not_lt.1 h⟩
    have hd₀ : dx D a x i₀ ≤ S.toReal :=
      hle i₀ fun i hi => by_contra fun h => Nat.find_min hex hi h
    rcases le_or_gt m i₀ with hm | hm
    · linarith [dx_mono D a hx hm]
    · obtain ⟨N, rfl⟩ : ∃ N, m = i₀ + N + 1 := ⟨m - i₀ - 1, by omega⟩
      have h := (ofReal_dx_sub_le D a hfin hx N i₀).trans ((chainHt_le_inf D a N _ _).trans hlt.le)
      have h' : dx D a x (i₀ + N + 1) - dx D a x i₀ ≤ ε := by
        rwa [ENNReal.ofReal_le_ofReal_iff hε.le] at h
      linarith
  · push Not at hex
    linarith [hle m fun i _ => hex i]

/-- Every point of `C` is within `2ε` of the corner of the root or of a crossing vertex. -/
theorem exists_center (hD : D.IsLength) (hfin : ∀ n k, k ∈ Scale.gen d 2 n → skelLen D a n k ≠ ⊤) {ε : ℝ}
    (hε : 0 < ε) (htop : ∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p ≠ ⊤) {x : Rd d}
    (hx : x ∈ cube a 1) :
    ∃ v ∈ ({(0, 0)} ∪ ⋃ j, crossSet D a ε j : Set (ℕ × (Fin d → ℕ))),
      D.internal (tripleCube a 1) x (cpt a v.1 v.2) ≤ ENNReal.ofReal (2 * ε) := by
  have hbdd : BddAbove (range (dx D a x)) := ⟨_, forall_mem_range.2 (dx_le D hfin hε htop hx)⟩
  set Δ := ⨆ m, dx D a x m
  have hΔ : ∀ m, dx D a x m ≤ Δ := fun m => le_ciSup hbdd m
  by_cases h2 : Δ ≤ 2 * ε
  · refine ⟨(0, 0), Or.inl rfl, ?_⟩
    have h := internal_cpt_le D a hD hfin hx 0 hΔ
    rw [kx_zero, dx_zero, sub_zero] at h
    rw [D.internal_comm]
    exact h.trans (ENNReal.ofReal_le_ofReal h2)
  · push Not at h2
    set j := ⌈(Δ - 2 * ε) / (ε / 2)⌉₊
    have hb : 0 < ε / 2 := by positivity
    have hj1 : Δ - 2 * ε ≤ lev ε j := by
      have := Nat.le_ceil ((Δ - 2 * ε) / (ε / 2))
      rw [div_le_iff₀ hb] at this
      exact this
    have hj2 : lev ε j < Δ - 2 * ε + ε / 2 := by
      have := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ Δ - 2 * ε) hb.le)
      rw [lev]
      have h' : (j : ℝ) * (ε / 2) < ((Δ - 2 * ε) / (ε / 2) + 1) * (ε / 2) := mul_lt_mul_of_pos_right this hb
      rw [add_mul, div_mul_cancel₀ _ hb.ne'] at h'
      linarith
    obtain ⟨M, hM⟩ : ∃ M, lev ε j + ε / 2 + ε < dx D a x M := exists_lt_of_lt_ciSup (by linarith)
    have hex : ∃ n, lev ε j ≤ dx D a x n := ⟨M, by linarith⟩
    classical
    set n₀ := Nat.find hex
    have hn₀ : lev ε j ≤ dx D a x n₀ := Nat.find_spec hex
    have hn₀M : n₀ ≤ M := Nat.find_min' hex (by linarith)
    have hpos : n₀ ≠ 0 := by
      intro h
      have := hn₀
      rw [h, dx_zero] at this
      linarith
    obtain ⟨n, hn⟩ : ∃ n, n₀ = n + 1 := Nat.exists_eq_succ_of_ne_zero hpos
    have hlt : dx D a x n < lev ε j := by
      have := Nat.find_min hex (show n < n₀ by omega)
      exact lt_of_not_ge this
    rw [hn] at hn₀ hn₀M
    refine ⟨(n + 1, kx a x (n + 1)), Or.inr (mem_iUnion.2 ⟨j, n, kx a x (n + 1), rfl, kx_mem_gen x (n + 1),
      ?_, hn₀, M - (n + 1), ?_⟩), ?_⟩
    · rw [par_kx hx]; exact hlt
    · rw [par_kx hx]
      have h := ofReal_dx_sub_le D a hfin hx (M - (n + 1)) (n + 1)
      rw [show n + 1 + (M - (n + 1)) + 1 = M + 1 by omega] at h
      have hmono := dx_mono D a hx (Nat.le_succ M)
      calc ENNReal.ofReal (lev ε j + ε / 2 + ε - dx D a x n)
          ≤ ENNReal.ofReal (len D a n (kx a x n) + (dx D a x (M + 1) - dx D a x (n + 1))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [dx_succ D a hx n]
            linarith
        _ = skelLen D a n (kx a x n) + ENNReal.ofReal (dx D a x (M + 1) - dx D a x (n + 1)) := by
            rw [ENNReal.ofReal_add (len_nonneg D a _ _) (by linarith [dx_mono D a hx (show n + 1 ≤ M + 1 by omega)]),
              len, ENNReal.ofReal_toReal (hfin _ _ (kx_mem_gen x n))]
        _ ≤ _ := add_le_add le_rfl h
    · rw [D.internal_comm]
      refine (internal_cpt_le D a hD hfin hx (n + 1) hΔ).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith

variable {a} in
/-- If the trimmed sum is finite, every edge length of the dyadic tree is finite. -/
theorem skelLen_ne_top {ε : ℝ} (htop : ∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p ≠ ⊤)
    (n : ℕ) (k : Fin d → ℕ) (hk : k ∈ Scale.gen d 2 n) : skelLen D a n k ≠ ⊤ := by
  by_cases hH : ENNReal.ofReal ε ≤ chainHtInf D a n k
  · refine ne_top_of_le_ne_top htop ?_
    have := ENNReal.le_tsum (f := fun p => (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p) (n, k)
    rwa [indicator_of_mem (show ((n, k) : ℕ × (Fin d → ℕ)) ∈ heavy D a ε from ⟨hk, hH⟩)] at this
  · exact ne_top_of_lt (((skelLen_le_chainHt D a 0 n k).trans (chainHt_le_inf D a 0 n k)).trans_lt
      ((not_le.1 hH).trans ENNReal.ofReal_lt_top))

/-- **The covering** (`MK:eq7.4#finite-generation-cover` and `#trimmed-core`/`#dfs-cover`, discrete form): a set of
vertices, of count at most `1 + (2^{d+1}/ε) Σ_v L_v 1{H_v ≥ ε}`, whose corners are `2ε`-centres for `(C, D^{3C})`. -/
theorem exists_cover (hD : D.IsLength) {ε : ℝ} (hε : 0 < ε)
    (htop : ∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p ≠ ⊤) :
    ∃ C : Set (ℕ × (Fin d → ℕ)), (∀ v ∈ C, v.2 ∈ Scale.gen d 2 v.1) ∧
      Measure.count C ≤ 1 + ENNReal.ofReal ((2 : ℝ) ^ (d + 1) / ε) *
        ∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p ∧
      ∀ x ∈ cube a 1, ∃ v ∈ C, D.internal (tripleCube a 1) x (cpt a v.1 v.2) ≤ ENNReal.ofReal (2 * ε) := by
  have hfin : ∀ n k, k ∈ Scale.gen d 2 n → skelLen D a n k ≠ ⊤ := skelLen_ne_top D htop
  refine ⟨{(0, 0)} ∪ ⋃ j, crossSet D a ε j, ?_, ?_, fun x hx => exists_center D a hD hfin hε htop hx⟩
  · rintro v (hv | hv)
    · rw [mem_singleton_iff] at hv; subst hv; rw [Scale.gen_zero]; exact Finset.mem_singleton_self _
    · obtain ⟨j, n, k, rfl, hk, -⟩ := mem_iUnion.1 hv
      exact hk
  · refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [Measure.count_singleton]
    refine (measure_iUnion_le _).trans ?_
    have hb0 : ENNReal.ofReal (ε / 2) ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have key : ENNReal.ofReal ((2 : ℝ) ^ (d + 1) / ε) * ENNReal.ofReal (ε / 2) = 2 ^ d := by
      rw [← ENNReal.ofReal_mul (by positivity), show (2 : ℝ) ^ (d + 1) / ε * (ε / 2) = 2 ^ d by
        field_simp; ring, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    refine (ENNReal.mul_le_mul_iff_left hb0 ENNReal.ofReal_ne_top).1 ?_
    rw [mul_right_comm, key]
    exact tsum_count_crossSet_le D a hfin hε

/-- `MK:eq7.4#finite-generation-cover` (radius `2ε`, stronger than the source's `4ε`): at every generation `N` the corners
of the generation-`N` cubes are covered by at most `1 + (2^{d+1}/ε) Σ_v L_v 1{H_v ≥ ε}` closed `D^{3C}`-balls of radius
`2ε` centred at corners in `C`, a bound uniform in `N`. -/
theorem corner_cover (hD : D.IsLength) {ε : ℝ} (hε : 0 < ε)
    (htop : ∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p ≠ ⊤) (N : ℕ) :
    ∃ S : Set (Rd d), S ⊆ cube a 1 ∧ (S.encard : ℝ≥0∞) ≤ 1 + ENNReal.ofReal ((2 : ℝ) ^ (d + 1) / ε) *
        ∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p ∧
      ∀ m ∈ Scale.gen d 2 N, ∃ c ∈ S, D.internal (tripleCube a 1) (cpt a N m) c ≤ ENNReal.ofReal (2 * ε) := by
  obtain ⟨C, hvalid, hcount, hcov⟩ := exists_cover D a hD hε htop
  refine ⟨(fun v : ℕ × (Fin d → ℕ) => cpt a v.1 v.2) '' C, ?_, ?_, fun m hm => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; exact cpt_mem_cube (hvalid v hv)
  · rw [Measure.count_apply (Set.to_countable _).measurableSet] at hcount
    exact (ENat.toENNReal_le.2 (Set.encard_image_le _ C)).trans hcount
  · obtain ⟨v, hv, h⟩ := hcov _ (cpt_mem_cube hm)
    exact ⟨_, mem_image_of_mem _ hv, h⟩

/-- `MK:eq7.4#compactness-limit`: if at every generation the corners are covered by at most `K` closed `D^{3C}`-balls of
radius `r` with centres in `C` (`K` independent of the generation), then `N_r(C; D^{3C}) ≤ K` (a limiting cover). -/
theorem cubeCount_le_of_corner_covers (hD : D.IsLength) {r : ℝ} {K : ℕ}
    (h : ∀ N, ∃ S : Set (Rd d), S ⊆ cube a 1 ∧ S.encard ≤ K ∧
      ∀ m ∈ Scale.gen d 2 N, ∃ c ∈ S, D.internal (tripleCube a 1) (cpt a N m) c ≤ ENNReal.ofReal r) :
    Scale.cubeCount D r a 1 ≤ K := by
  classical
  have hf : ∀ N, ∃ f : Fin K → Rd d, (∀ i, f i ∈ cube a 1) ∧
      ∀ m ∈ Scale.gen d 2 N, ∃ i, D.internal (tripleCube a 1) (cpt a N m) (f i) ≤ ENNReal.ofReal r := by
    intro N
    obtain ⟨S, hSC, hSK, hcov⟩ := h N
    obtain ⟨c₀, hc₀S, -⟩ := hcov 0 (Scale.mem_gen.2 fun i => by positivity)
    have hSfin : S.Finite := Set.finite_of_encard_le_coe hSK
    have hcard : hSfin.toFinset.card ≤ K := by
      rw [← Set.ncard_eq_toFinset_card S hSfin]
      exact (Set.encard_le_coe_iff_finite_ncard_le.1 hSK).2
    set e := hSfin.toFinset.equivFin
    refine ⟨fun i => if hi : (i : ℕ) < hSfin.toFinset.card then ((e.symm ⟨i, hi⟩ : hSfin.toFinset) : Rd d) else c₀,
      fun i => ?_, fun m hm => ?_⟩
    · dsimp only
      split_ifs with hi
      · exact hSC (hSfin.mem_toFinset.1 (e.symm ⟨i, hi⟩).2)
      · exact hSC hc₀S
    · obtain ⟨c, hcS, hc⟩ := hcov m hm
      have hcF : c ∈ hSfin.toFinset := hSfin.mem_toFinset.2 hcS
      refine ⟨⟨e ⟨c, hcF⟩, (e ⟨c, hcF⟩).2.trans_le hcard⟩, ?_⟩
      dsimp only
      rw [dite_eq_left (e ⟨c, hcF⟩).2]
      simpa using hc
  choose f hfC hfcov using hf
  have hcpt : IsCompact (Set.univ.pi fun _ : Fin K => cube a 1) :=
    isCompact_univ_pi fun _ => Scale.isCompact_cube a 1
  obtain ⟨g, hg, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := f) fun N => Set.mem_univ_pi.2 (hfC N)
  have hgC : ∀ i, g i ∈ cube a 1 := fun i => Set.mem_univ_pi.1 hg i
  have hcont := D.continuousOn_internal hD (Scale.isOpen_tripleCube a 1)
  have hcov : ∀ x ∈ cube a 1, ∃ i, D.internal (tripleCube a 1) x (g i) ≤ ENNReal.ofReal r := by
    intro x hx
    choose ι hι using fun j => hfcov (φ j) (kx a x (φ j)) (kx_mem_gen x (φ j))
    obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber ι
    have hx3 : x ∈ tripleCube a 1 := Scale.cube_subset_tripleCube one_pos hx
    have h1 : Tendsto (fun j => (cpt a (φ j) (kx a x (φ j)), f (φ j) i)) atTop
        (𝓝[tripleCube a 1 ×ˢ tripleCube a 1] (x, g i)) :=
      tendsto_nhdsWithin_iff.2 ⟨((cpt_tendsto a hx).comp hφ.tendsto_atTop).prodMk_nhds
        (((continuous_apply i).tendsto g).comp hlim), Eventually.of_forall fun j =>
          ⟨cpt_mem_triple (kx_mem_gen x (φ j)), Scale.cube_subset_tripleCube one_pos (hfC _ i)⟩⟩
    have hT := (hcont _ ⟨hx3, Scale.cube_subset_tripleCube one_pos (hgC i)⟩).tendsto.comp h1
    have hfreq : ∃ᶠ j in atTop, D.internal (tripleCube a 1) (cpt a (φ j) (kx a x (φ j))) (f (φ j) i) ∈
        Iic (ENNReal.ofReal r) := by
      refine Nat.frequently_atTop_iff_infinite.2 ((Set.infinite_coe_iff.1 hi).mono fun j hj => ?_)
      have hj' : ι j = i := hj
      have := hι j
      rw [hj'] at this
      exact this
    exact ⟨i, isClosed_Iic.mem_of_frequently_of_tendsto hfreq hT⟩
  have hcc : Scale.cubeCount D r a 1 ≤ (Set.range g).encard := by
    unfold Scale.cubeCount internalCoverNum
    refine iInf_le_of_le _ (iInf_le_of_le ?_ (iInf_le _ ?_))
    · rintro _ ⟨i, rfl⟩; exact Scale.cube_subset_tripleCube one_pos (hgC i)
    · intro x hx
      obtain ⟨i, hi⟩ := hcov x hx
      exact ⟨g i, mem_range_self i, hi⟩
  refine hcc.trans ?_
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- (7.4) with the trimmed sum written as a sum of indicators. -/
theorem cubeExcess_le (hD : D.IsLength) {ε : ℝ} (hε : 0 < ε) :
    Scale.cubeExcess D (2 * ε) a 1 ≤ ENNReal.ofReal ((2 : ℝ) ^ (d + 1) / ε) *
      ∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p := by
  by_cases htop : ∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p = ⊤
  · rw [htop, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    exact le_top
  obtain ⟨C, hvalid, hcount, hcov⟩ := exists_cover D a hD hε htop
  have hcc : Scale.cubeCount D (2 * ε) a 1 ≤ ((fun v : ℕ × (Fin d → ℕ) => cpt a v.1 v.2) '' C).encard := by
    unfold Scale.cubeCount internalCoverNum
    refine iInf_le_of_le _ (iInf_le_of_le ?_ (iInf_le _ ?_))
    · rintro _ ⟨v, hv, rfl⟩; exact cpt_mem_triple (hvalid v hv)
    · intro x hx
      obtain ⟨v, hv, h⟩ := hcov x hx
      exact ⟨_, mem_image_of_mem _ hv, h⟩
  have hcc' : (Scale.cubeCount D (2 * ε) a 1 : ℝ≥0∞) ≤ Measure.count C := by
    rw [Measure.count_apply (Set.to_countable _).measurableSet]
    exact (ENat.toENNReal_le.2 hcc).trans (ENat.toENNReal_le.2 (Set.encard_image_le _ C))
  unfold Scale.cubeExcess
  exact tsub_le_iff_left.2 (hcc'.trans hcount)

end Trimmed

open Trimmed in
/-- TT-1: (7.4), deterministic, radius `2ε` (the paper's `4ε` follows by monotonicity). -/
theorem cubeExcess_le_trimmed (D : ContMetric d) (hD : D.IsLength) (a : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Scale.cubeExcess D (2 * ε) a 1 ≤ ENNReal.ofReal ((2 : ℝ) ^ (d + 1) / ε) *
      ∑' p : ℕ × (Fin d → ℕ), if p.2 ∈ Scale.gen d 2 p.1 ∧ ENNReal.ofReal ε ≤ chainHtInf D a p.1 p.2
        then skelLen D a p.1 p.2 else 0 := by
  have hsum : (∑' p : ℕ × (Fin d → ℕ), if p.2 ∈ Scale.gen d 2 p.1 ∧ ENNReal.ofReal ε ≤ chainHtInf D a p.1 p.2
      then skelLen D a p.1 p.2 else 0) = ∑' p, (heavy D a ε).indicator (fun q => skelLen D a q.1 q.2) p := by
    refine tsum_congr fun p => ?_
    by_cases h : p ∈ heavy D a ε
    · rw [Set.indicator_of_mem h, ite_eq_left (show p.2 ∈ Scale.gen d 2 p.1 ∧ _ from h)]
    · rw [Set.indicator_of_notMem h, ite_eq_right (show ¬(p.2 ∈ Scale.gen d 2 p.1 ∧ _) from h)]
  rw [hsum]
  exact Trimmed.cubeExcess_le D a hD hε

end CriticalCase.MK.Crit
