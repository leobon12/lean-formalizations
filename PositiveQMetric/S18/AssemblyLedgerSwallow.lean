import PositiveQMetric.S18.AssemblyLedger
import PositiveQMetric.S18.AssemblyScenes
import PositiveQMetric.S18.AssemblyChainOpen

/-!
# SV-18.21 with swallowed shortcuts: the faithful ledger of one shifted output

Lemma 13.30's ledger (paper text lines 4476–4505; blueprint SV-18.21, "ledger with
swallowed shortcuts"). Along the common unit-speed `D_h`-path `P`, for the output
`Z₀`:

* every label `j` of the active union outside `Z₀` has a **shortcut interval**
  `[sa j, sb j]` of length `≥ b q S` (Proposition 13.19's active alternative,
  `hshort_of_activeInterval`), pairwise disjoint;
* every label `i ∈ Z₀` has a **restoration interval** `[ra i, rb i]`; it may swallow
  some shortcut intervals (`Sw i`, inside it), and its **hybrid** cost (restoration
  after the insertions of the swallowed shortcuts, Proposition 13.19's third clause /
  S17's hybrid obligation) is `≤ C·(|I_i| − Σ_{Sw i}|J|) + c₁ Σ_{Sw i}|J| + 2A_rest qS`;
* the retained shortcuts `Ret` are the others; retained shortcuts and restorations are
  pairwise disjoint; off them the target weight is `≤ 1` and `E ≤ C D`.

`shifted_ledger_swallow`: with near-maximality at the shifted field,
`(C − c₁) b |U \ Z₀| q S ≤ 2 A_rest k q S + δ S` (PR-SV-18-B2's ledger). This replaces
the single-interval-per-label requirement of `shifted_ledger_on_common_path`, which
S17's data (active interval and restoration intervals differ) do not supply.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open Classical in
/-- **SV-18.21, the ledger with swallowed shortcuts.** -/
theorem shifted_ledger_swallow {X α : Type*} [DecidableEq α] (D E : ExtMetric X)
    (K : Set X) (w : X → ℝ) (P : ℝ → X) {L C c₁ bl Arest q S δ : ℝ} {k : ℕ}
    (hL : 0 ≤ L) (hC : 0 < C) (hc₁ : 0 ≤ c₁) (hCc : c₁ < C) (hArest : 0 ≤ Arest)
    (hq : 0 < q) (hS : 0 < S)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve P 0 L) (hPK : MapsTo P (Icc 0 L) K)
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L))
    (Ushort Z₀ Ret : Finset α) (Sw : α → Finset α) (hZ₀k : Z₀.card ≤ k)
    (hRetU : Ret ⊆ Ushort) (hSwU : ∀ i ∈ Z₀, Sw i ⊆ Ushort)
    (hcoverU : ∀ j ∈ Ushort, j ∈ Ret ∨ ∃ i ∈ Z₀, j ∈ Sw i)
    (hRetSw : ∀ i ∈ Z₀, Disjoint Ret (Sw i))
    (hSwSw : ∀ i ∈ Z₀, ∀ i' ∈ Z₀, i ≠ i' → Disjoint (Sw i) (Sw i'))
    (hUZ : Disjoint Ushort Z₀)
    (sa sb ra rb : α → ℝ) (hsab : ∀ j ∈ Ushort, sa j ≤ sb j) (hrab : ∀ i ∈ Z₀, ra i ≤ rb i)
    (hsdisj : ∀ j ∈ Ushort, ∀ j' ∈ Ushort, j ≠ j' →
      Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j')))
    (hswin : ∀ i ∈ Z₀, ∀ j ∈ Sw i, ra i ≤ sa j ∧ sb j ≤ rb i)
    -- the chain intervals: retained shortcuts and restorations
    (hsubR : ∀ j ∈ Ret, 0 ≤ sa j ∧ sb j ≤ L) (hsubZ : ∀ i ∈ Z₀, 0 ≤ ra i ∧ rb i ≤ L)
    (hdisjRZ : ∀ j ∈ Ret, ∀ i ∈ Z₀, Disjoint (Icc (sa j) (sb j)) (Icc (ra i) (rb i)))
    (hdisjZZ : ∀ i ∈ Z₀, ∀ i' ∈ Z₀, i ≠ i' → Disjoint (Icc (ra i) (rb i)) (Icc (ra i') (rb i')))
    (hweight : ∀ x y, 0 ≤ x → x < y → y ≤ L →
      (∀ j ∈ Ret, Disjoint (Ioo x y) (Ioo (sa j) (sb j))) →
      (∀ i ∈ Z₀, Disjoint (Ioo x y) (Ioo (ra i) (rb i))) → ∀ τ ∈ Icc x y, w (P τ) ≤ 1)
    (hshortlen : ∀ j ∈ Ushort, bl * q * S ≤ sb j - sa j)
    (hshort : ∀ j ∈ Ret,
      E.weightedDistOn w K (P (sa j), P (sb j)) ≤ ENNReal.ofReal (c₁ * (sb j - sa j)))
    (hhybrid : ∀ i ∈ Z₀, E.weightedDistOn w K (P (ra i), P (rb i)) ≤
      ENNReal.ofReal (C * ((rb i - ra i) - ∑ j ∈ Sw i, (sb j - sa j)) +
        c₁ * ∑ j ∈ Sw i, (sb j - sa j) + 2 * Arest * q * S))
    (hlower : ENNReal.ofReal (C * L - δ * S) ≤ E.weightedDistOn w K (P 0, P L)) :
    (C - c₁) * bl * (Ushort.card : ℝ) * q * S ≤ 2 * Arest * k * q * S + δ * S := by
  have hRZ : Disjoint Ret Z₀ := Finset.disjoint_of_subset_left hRetU hUZ
  set T := Ret ∪ Z₀ with hT
  let a : α → ℝ := fun i => if i ∈ Z₀ then ra i else sa i
  let b : α → ℝ := fun i => if i ∈ Z₀ then rb i else sb i
  let sw : α → ℝ := fun i => ∑ j ∈ Sw i, (sb j - sa j)
  let cost : α → ℝ := fun i =>
    if i ∈ Z₀ then C * ((rb i - ra i) - sw i) + c₁ * sw i + 2 * Arest * q * S
    else c₁ * (sb i - sa i)
  have hnotZ : ∀ j ∈ Ret, j ∉ Z₀ := fun j hj => Finset.disjoint_left.mp hRZ hj
  have hswle : ∀ i ∈ Z₀, 0 ≤ sw i ∧ sw i ≤ rb i - ra i := by
    intro i hi
    refine ⟨Finset.sum_nonneg fun j hj => sub_nonneg.mpr (hsab j (hSwU i hi hj)), ?_⟩
    exact sum_length_disjoint_Icc_le (Sw i) sa sb (fun j hj => hsab j (hSwU i hi hj))
      (fun j hj => hswin i hi j hj)
      (fun j hj j' hj' hjj' => hsdisj j (hSwU i hi hj) j' (hSwU i hi hj') hjj') (hrab i hi)
  have hab : ∀ i ∈ T, a i ≤ b i := by
    intro i hi
    by_cases hiZ : i ∈ Z₀
    · simp only [a, b, hiZ, ite_true]; exact hrab i hiZ
    · have hiR : i ∈ Ret := (Finset.mem_union.mp hi).resolve_right hiZ
      simp only [a, b, hiZ, ite_false]; exact hsab i (hRetU hiR)
  have hsub : ∀ i ∈ T, 0 ≤ a i ∧ b i ≤ L := by
    intro i hi
    by_cases hiZ : i ∈ Z₀
    · simp only [a, b, hiZ, ite_true]; exact hsubZ i hiZ
    · have hiR : i ∈ Ret := (Finset.mem_union.mp hi).resolve_right hiZ
      simp only [a, b, hiZ, ite_false]; exact hsubR i hiR
  have hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)) := by
    intro i hi j hj hij
    by_cases hiZ : i ∈ Z₀ <;> by_cases hjZ : j ∈ Z₀
    · simp only [a, b, hiZ, hjZ, ite_true]; exact hdisjZZ i hiZ j hjZ hij
    · have hjR : j ∈ Ret := (Finset.mem_union.mp hj).resolve_right hjZ
      simp only [a, b, hiZ, hjZ, ite_true, ite_false]; exact (hdisjRZ j hjR i hiZ).symm
    · have hiR : i ∈ Ret := (Finset.mem_union.mp hi).resolve_right hiZ
      simp only [a, b, hiZ, hjZ, ite_true, ite_false]; exact hdisjRZ i hiR j hjZ
    · have hiR : i ∈ Ret := (Finset.mem_union.mp hi).resolve_right hiZ
      have hjR : j ∈ Ret := (Finset.mem_union.mp hj).resolve_right hjZ
      simp only [a, b, hiZ, hjZ, ite_false]; exact hsdisj i (hRetU hiR) j (hRetU hjR) hij
  have hw : ∀ x y, 0 ≤ x → x < y → y ≤ L →
      (∀ i ∈ T, Disjoint (Ioo x y) (Ioo (a i) (b i))) → ∀ τ ∈ Icc x y, w (P τ) ≤ 1 := by
    intro x y hx hxy hyL hgap
    refine hweight x y hx hxy hyL (fun j hj => ?_) (fun i hi => ?_)
    · have := hgap j (Finset.mem_union_left _ hj)
      simpa only [a, b, hnotZ j hj, ite_false] using this
    · have := hgap i (Finset.mem_union_right _ hi)
      simpa only [a, b, hi, ite_true] using this
  have hcost0 : ∀ i ∈ T, 0 ≤ cost i := by
    intro i hi
    by_cases hiZ : i ∈ Z₀
    · simp only [cost, hiZ, ite_true]
      obtain ⟨h1, h2⟩ := hswle i hiZ
      have : 0 ≤ (rb i - ra i) - sw i := by linarith
      positivity
    · have hiR : i ∈ Ret := (Finset.mem_union.mp hi).resolve_right hiZ
      simp only [cost, hiZ, ite_false]
      exact mul_nonneg hc₁ (sub_nonneg.mpr (hsab i (hRetU hiR)))
  have hcost : ∀ i ∈ T, E.weightedDistOn w K (P (a i), P (b i)) ≤ ENNReal.ofReal (cost i) := by
    intro i hi
    by_cases hiZ : i ∈ Z₀
    · simp only [a, b, cost, hiZ, ite_true]; exact hhybrid i hiZ
    · have hiR : i ∈ Ret := (Finset.mem_union.mp hi).resolve_right hiZ
      simp only [a, b, cost, hiZ, ite_false]; exact hshort i hiR
  have hchain := shortcut_chain_on_metrics_open D E K w P hL hC hcomp hP hPK hunit T a b cost hab
    hsub hdisj hw hcost0 hcost
  -- bookkeeping
  have hlenT : ∑ i ∈ T, (b i - a i) =
      ∑ j ∈ Ret, (sb j - sa j) + ∑ i ∈ Z₀, (rb i - ra i) := by
    rw [hT, Finset.sum_union hRZ]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by simp only [a, b, hnotZ j hj, ite_false]
    · exact Finset.sum_congr rfl fun i hi => by simp only [a, b, hi, ite_true]
  have hcostT : ∑ i ∈ T, cost i = c₁ * ∑ j ∈ Ret, (sb j - sa j) +
      ∑ i ∈ Z₀, (C * ((rb i - ra i) - sw i) + c₁ * sw i + 2 * Arest * q * S) := by
    rw [hT, Finset.sum_union hRZ, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by simp only [cost, hnotZ j hj, ite_false]
    · exact Finset.sum_congr rfl fun i hi => by simp only [cost, hi, ite_true]
  have hpart : ∑ j ∈ Ushort, (sb j - sa j) =
      ∑ j ∈ Ret, (sb j - sa j) + ∑ i ∈ Z₀, sw i := by
    have hU : Ushort = Ret ∪ Z₀.biUnion Sw := by
      ext j
      constructor
      · intro hj
        rcases hcoverU j hj with h | ⟨i, hi, hji⟩
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hji⟩)
      · intro hj
        rcases Finset.mem_union.mp hj with h | h
        · exact hRetU h
        · obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.mp h
          exact hSwU i hi hji
    have hdisjRB : Disjoint Ret (Z₀.biUnion Sw) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun i hi => hRetSw i hi
    rw [hU, Finset.sum_union hdisjRB, Finset.sum_biUnion]
    intro i hi i' hi' hii'
    exact hSwSw i hi i' hi' hii'
  have hTL : ∑ i ∈ T, (b i - a i) ≤ L := by
    have := sum_length_disjoint_Icc_le T a b hab hsub hdisj hL
    linarith
  set sR := ∑ j ∈ Ret, (sb j - sa j) with hsR
  set sZ := ∑ i ∈ Z₀, (rb i - ra i) with hsZ
  set sW := ∑ i ∈ Z₀, sw i with hsW
  have hcostT' : ∑ i ∈ T, cost i =
      c₁ * sR + (C * sZ - C * sW + c₁ * sW + Z₀.card * (2 * Arest * q * S)) := by
    rw [hcostT, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  set Ub := C * (L - ∑ i ∈ T, (b i - a i)) + ∑ i ∈ T, cost i with hUbdef
  have hUb : Ub = C * L - (C - c₁) * (sR + sW) + Z₀.card * (2 * Arest * q * S) := by
    rw [hUbdef, hlenT, hcostT']; ring
  have hUb0 : 0 ≤ Ub := by
    have h1 : 0 ≤ C * (L - ∑ i ∈ T, (b i - a i)) := mul_nonneg hC.le (by linarith)
    have h2 : 0 ≤ ∑ i ∈ T, cost i := Finset.sum_nonneg hcost0
    rw [hUbdef]; exact add_nonneg h1 h2
  have hreal : C * L - δ * S ≤ Ub := by
    rcases (ENNReal.ofReal_le_ofReal_iff' (p := C * L - δ * S) (q := Ub)).mp
      (hlower.trans hchain) with h | h
    · exact h
    · linarith
  have hsUlow : (Ushort.card : ℝ) * (bl * q * S) ≤ sR + sW := by
    rw [← hpart, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hshortlen
  have hZk : (Z₀.card : ℝ) ≤ k := by exact_mod_cast hZ₀k
  have hCc' : 0 ≤ C - c₁ := sub_nonneg.mpr hCc.le
  have hkey : (C - c₁) * (sR + sW) ≤ Z₀.card * (2 * Arest * q * S) + δ * S := by
    rw [hUb] at hreal; linarith
  have hAqS : 0 ≤ 2 * Arest * q * S := by positivity
  calc (C - c₁) * bl * (Ushort.card : ℝ) * q * S
      = (C - c₁) * ((Ushort.card : ℝ) * (bl * q * S)) := by ring
    _ ≤ (C - c₁) * (sR + sW) := mul_le_mul_of_nonneg_left hsUlow hCc'
    _ ≤ Z₀.card * (2 * Arest * q * S) + δ * S := hkey
    _ ≤ k * (2 * Arest * q * S) + δ * S := by gcongr
    _ = 2 * Arest * k * q * S + δ * S := by ring

open Classical in
/-- SV-18.20–.21 data of one realization for one output family `fam`, with the
**faithful** ledger: shortcut intervals `[sa j, sb j]` of the active labels on the
common path (their active intervals), and for each output `Z` its retained shortcuts,
swallowed shortcuts and restoration intervals with hybrid costs (S17's activity and
hybrid obligations). Generalizes `S18LedgerScene`. -/
structure S18LedgerSceneSw {X α : Type*} [DecidableEq α] (D E : ExtMetric X) (K : Set X)
    (fam : Finset (Finset α)) (q δ : ℝ) (k m : ℕ) (κ Cl c₁ bl Arest H₀ : ℝ) where
  P : ℝ → X
  L : ℝ
  S : ℝ
  hL : 0 ≤ L
  hS : 0 < S
  hq : 0 < q
  hCl : 0 < Cl
  hc₁ : 0 ≤ c₁
  hCc : c₁ < Cl
  hArest : 0 ≤ Arest
  hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal Cl * D (x, y)
  hP : D.IsCurve P 0 L
  hPK : MapsTo P (Icc 0 L) K
  hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L)
  /-- SV-18.20: visit windows and the visited labels. -/
  ia : α → ℝ
  ib : α → ℝ
  visited : Finset α
  hab : ∀ i ∈ visited, ia i ≤ ib i
  hsub : ∀ i ∈ visited, 0 ≤ ia i ∧ ib i ≤ L
  hdisj : ∀ i ∈ visited, ∀ j ∈ visited, i ≠ j →
    Disjoint (Icc (ia i) (ib i)) (Icc (ia j) (ib j))
  charge : ℝ
  M : ℝ
  hcharge : 0 < charge
  hlen : ∀ i ∈ visited, charge * q * S ≤ ib i - ia i
  hcap : L ≤ M * S
  hH₀ : M / charge ≤ H₀
  activeOf : Finset α → Finset α
  hvis : ∀ Z ∈ fam, Z ⊆ visited
  hactsub : ∀ Z ∈ fam, activeOf Z ⊆ Z
  hactcard : ∀ Z ∈ fam, ⌈κ * (m : ℝ)⌉₊ ≤ (activeOf Z).card
  hZk : ∀ Z ∈ fam, Z.card ≤ k
  /-- SV-18.21: shortcut intervals of the active labels (active intervals on the
  common path), pairwise disjoint, of length `≥ b q S`. -/
  sa : α → ℝ
  sb : α → ℝ
  hsab : ∀ j ∈ fam.biUnion activeOf, sa j ≤ sb j
  hsdisj : ∀ j ∈ fam.biUnion activeOf, ∀ j' ∈ fam.biUnion activeOf, j ≠ j' →
    Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j'))
  hshortlen : ∀ j ∈ fam.biUnion activeOf, bl * q * S ≤ sb j - sa j
  /-- Per output: target weight, retained and swallowed shortcuts, restorations. -/
  w : Finset α → X → ℝ
  Ret : Finset α → Finset α
  Sw : Finset α → α → Finset α
  ra : Finset α → α → ℝ
  rb : Finset α → α → ℝ
  hRetU : ∀ Z ∈ fam, Ret Z ⊆ fam.biUnion activeOf \ Z
  hSwU : ∀ Z ∈ fam, ∀ i ∈ Z, Sw Z i ⊆ fam.biUnion activeOf \ Z
  hcoverU : ∀ Z ∈ fam, ∀ j ∈ fam.biUnion activeOf \ Z, j ∈ Ret Z ∨ ∃ i ∈ Z, j ∈ Sw Z i
  hRetSw : ∀ Z ∈ fam, ∀ i ∈ Z, Disjoint (Ret Z) (Sw Z i)
  hSwSw : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' → Disjoint (Sw Z i) (Sw Z i')
  hrab : ∀ Z ∈ fam, ∀ i ∈ Z, ra Z i ≤ rb Z i
  hswin : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ j ∈ Sw Z i, ra Z i ≤ sa j ∧ sb j ≤ rb Z i
  hsubR : ∀ Z ∈ fam, ∀ j ∈ Ret Z, 0 ≤ sa j ∧ sb j ≤ L
  hsubZ : ∀ Z ∈ fam, ∀ i ∈ Z, 0 ≤ ra Z i ∧ rb Z i ≤ L
  hdisjRZ : ∀ Z ∈ fam, ∀ j ∈ Ret Z, ∀ i ∈ Z,
    Disjoint (Icc (sa j) (sb j)) (Icc (ra Z i) (rb Z i))
  hdisjZZ : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' →
    Disjoint (Icc (ra Z i) (rb Z i)) (Icc (ra Z i') (rb Z i'))
  hweight : ∀ Z ∈ fam, ∀ x y, 0 ≤ x → x < y → y ≤ L →
    (∀ j ∈ Ret Z, Disjoint (Ioo x y) (Ioo (sa j) (sb j))) →
    (∀ i ∈ Z, Disjoint (Ioo x y) (Ioo (ra Z i) (rb Z i))) → ∀ τ ∈ Icc x y, w Z (P τ) ≤ 1
  hshort : ∀ Z ∈ fam, ∀ j ∈ Ret Z,
    E.weightedDistOn (w Z) K (P (sa j), P (sb j)) ≤ ENNReal.ofReal (c₁ * (sb j - sa j))
  hhybrid : ∀ Z ∈ fam, ∀ i ∈ Z, E.weightedDistOn (w Z) K (P (ra Z i), P (rb Z i)) ≤
    ENNReal.ofReal (Cl * ((rb Z i - ra Z i) - ∑ j ∈ Sw Z i, (sb j - sa j)) +
      c₁ * ∑ j ∈ Sw Z i, (sb j - sa j) + 2 * Arest * q * S)
  hlower : ∀ Z ∈ fam,
    ENNReal.ofReal (Cl * L - δ * S) ≤ E.weightedDistOn (w Z) K (P 0, P L)

open Classical in
/-- The faithful ledger scene gives the per-realization ledger of `hgeom`. -/
theorem S18LedgerSceneSw.ledger {X α : Type*} [DecidableEq α] {D E : ExtMetric X} {K : Set X}
    {fam : Finset (Finset α)} {q δ : ℝ} {k m : ℕ} {κ Cl c₁ bl Arest H₀ : ℝ}
    (sc : S18LedgerSceneSw D E K fam q δ k m κ Cl c₁ bl Arest H₀) :
    ∃ (visited : Finset α) (activeOf : Finset α → Finset α) (S : ℝ), 0 < S ∧
      (visited.card : ℝ) ≤ H₀ / q ∧
      ∀ Z ∈ fam, Z ⊆ visited ∧ activeOf Z ⊆ Z ∧ ⌈κ * (m : ℝ)⌉₊ ≤ (activeOf Z).card ∧
        (Cl - c₁) * bl * (((fam.biUnion activeOf) \ Z).card : ℝ) * q * S ≤
          2 * Arest * k * q * S + δ * S := by
  refine ⟨sc.visited, sc.activeOf, sc.S, sc.hS, ?_, fun Z hZ => ⟨sc.hvis Z hZ, sc.hactsub Z hZ,
    sc.hactcard Z hZ, ?_⟩⟩
  · have hv := visited_card_on_common_path sc.visited sc.ia sc.ib sc.hq sc.hS sc.hcharge
      sc.hsub sc.hlen (fun i hi j hj hij => (sc.hdisj i hi j hj hij).mono Ioo_subset_Icc_self
        Ioo_subset_Icc_self) sc.hL sc.hcap
    exact hv.trans (div_le_div_of_nonneg_right sc.hH₀ sc.hq.le)
  · have hU : ∀ j ∈ fam.biUnion sc.activeOf \ Z, j ∈ fam.biUnion sc.activeOf :=
      fun j hj => (Finset.mem_sdiff.mp hj).1
    exact shifted_ledger_swallow D E K (sc.w Z) sc.P sc.hL sc.hCl sc.hc₁ sc.hCc sc.hArest
      sc.hq sc.hS sc.hcomp sc.hP sc.hPK sc.hunit (fam.biUnion sc.activeOf \ Z) Z (sc.Ret Z)
      (sc.Sw Z) (sc.hZk Z hZ) (sc.hRetU Z hZ) (sc.hSwU Z hZ) (sc.hcoverU Z hZ) (sc.hRetSw Z hZ)
      (sc.hSwSw Z hZ) Finset.sdiff_disjoint sc.sa sc.sb (sc.ra Z) (sc.rb Z)
      (fun j hj => sc.hsab j (hU j hj)) (sc.hrab Z hZ)
      (fun j hj j' hj' hjj' => sc.hsdisj j (hU j hj) j' (hU j' hj') hjj') (sc.hswin Z hZ)
      (sc.hsubR Z hZ) (sc.hsubZ Z hZ) (sc.hdisjRZ Z hZ) (sc.hdisjZZ Z hZ) (sc.hweight Z hZ)
      (fun j hj => sc.hshortlen j (hU j hj)) (sc.hshort Z hZ) (sc.hhybrid Z hZ) (sc.hlower Z hZ)

end PositiveQMetric

#print axioms PositiveQMetric.shifted_ledger_swallow
#print axioms PositiveQMetric.S18LedgerSceneSw.ledger
