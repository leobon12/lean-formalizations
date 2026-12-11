import PositiveQMetric.S17.LocalContract

/-!
# SV-17.16 (hybrids): restoration after canonical insertions in other regions

Proposition 13.19 (last sentence) and Lemma 13.25, paper pp. 68–69 and 75,
text lines 3618–3619, 3677–3681 and 3974–3981: "Restoration remains valid
after inserting canonical paths in those other regions, using the original
target contacts … No competitor-length bound is applied to an inserted
canonical path."

A finite hybrid code (`FiniteHybridCode`, literal incidences of SV-17.21)
alternates original slots `[2i/N, (2i+1)/N]` (affine reparametrizations of the
retained original intervals) and inserted slots `[(2i+1)/N, (2i+2)/N]`
(`N = 2n+1`), whose images lie in other working regions. If those regions miss
a set `S`, every interval of the assembled path inside `S` lies in a single
original slot (`hybrid_slot_of_avoid`), where the assembled path is the original
path composed with an increasing affine map. Hence the local span, local curve
and activity statements of the original path transfer to the assembled path on
`S`-intervals — exactly the intervals Lemma 13.25 uses (`WSpan`, `WCurve`).
No metric statement about an inserted curve is made or used.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- Inserted slot times map into their other working region. -/
theorem hybrid_inserted_slot {c : FiniteHybridCode X n} (hc : HybridIncidences c)
    {other : Fin n → Set X} (hconf : HybridConfined other c) (i : Fin n) {τ : ℝ}
    (h1 : (2 * (i : ℝ) + 1) / (2 * n + 1) ≤ τ) (h2 : τ ≤ (2 * (i : ℝ) + 2) / (2 * n + 1)) :
    IccExtend zero_le_one (hybridAssembled c) τ ∈ other i := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  have hu0 : 0 ≤ (2 * n + 1) * τ - (2 * (i : ℝ) + 1) := by
    rw [div_le_iff₀ hN] at h1; linarith
  have hu1 : (2 * n + 1) * τ - (2 * (i : ℝ) + 1) ≤ 1 := by
    rw [le_div_iff₀ hN] at h2; linarith
  have hτ : (2 * (i : ℝ) + 1 + ((2 * n + 1) * τ - (2 * (i : ℝ) + 1))) / (2 * n + 1) = τ := by
    field_simp; ring
  have := hc.2.2.2.2.2.2 i ⟨_, hu0, hu1⟩
  simp only [hτ] at this
  rw [this]
  exact hconf i (mem_univ _)

/-- Original slot times: the assembled path is the original path composed with
the increasing affine slot map. -/
theorem hybrid_original_slot {c : FiniteHybridCode X n} (hc : HybridIncidences c)
    (i : Fin (n + 1)) {τ : ℝ}
    (h1 : (2 * (i : ℝ)) / (2 * n + 1) ≤ τ) (h2 : τ ≤ (2 * (i : ℝ) + 1) / (2 * n + 1)) :
    IccExtend zero_le_one (hybridAssembled c) τ =
      IccExtend zero_le_one (hybridOriginal c) (hybridStart c i +
        ((2 * n + 1) * τ - 2 * (i : ℝ)) * (hybridStop c i - hybridStart c i)) := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  have hu0 : 0 ≤ (2 * n + 1) * τ - 2 * (i : ℝ) := by
    rw [div_le_iff₀ hN] at h1; linarith
  have hu1 : (2 * n + 1) * τ - 2 * (i : ℝ) ≤ 1 := by
    rw [le_div_iff₀ hN] at h2; linarith
  have hτ : (2 * (i : ℝ) + ((2 * n + 1) * τ - 2 * (i : ℝ))) / (2 * n + 1) = τ := by
    field_simp; ring
  have := hc.2.2.2.2.2.1 i ⟨_, hu0, hu1⟩
  simp only [hτ] at this
  exact this

/-- An interval of the assembled path inside a set missed by every other
working region lies in a single original slot. -/
theorem hybrid_slot_of_avoid {c : FiniteHybridCode X n} (hc : HybridIncidences c)
    {other : Fin n → Set X} (hconf : HybridConfined other c) {S : Set X}
    (hdisj : ∀ i, Disjoint (other i) S) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hS : MapsTo (IccExtend zero_le_one (hybridAssembled c)) (Icc s t) S) :
    ∃ i : Fin (n + 1), (2 * (i : ℝ)) / (2 * n + 1) ≤ s ∧ t ≤ (2 * (i : ℝ) + 1) / (2 * n + 1) := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  have hbad : ∀ (i : Fin n) τ, τ ∈ Icc s t → (2 * (i : ℝ) + 1) / (2 * n + 1) ≤ τ →
      τ ≤ (2 * (i : ℝ) + 2) / (2 * n + 1) → False := fun i τ hτ h1 h2 =>
    Set.disjoint_left.mp (hdisj i) (hybrid_inserted_slot hc hconf i h1 h2) (hS hτ)
  set k := ⌊(2 * n + 1) * s⌋₊ with hk
  have hkle : (k : ℝ) ≤ (2 * n + 1) * s := Nat.floor_le (by positivity)
  have hklt : (2 * n + 1) * s < k + 1 := Nat.lt_floor_add_one _
  have hkN : (k : ℝ) ≤ 2 * n + 1 := hkle.trans (by nlinarith)
  rcases Nat.even_or_odd' k with ⟨i, hi | hi⟩
  · have hin : i ≤ n := by
      have : (2 * i : ℝ) ≤ 2 * n + 1 := by rw [hi] at hkN; exact_mod_cast hkN
      have : (2 * i : ℕ) ≤ 2 * n + 1 := by exact_mod_cast this
      omega
    refine ⟨⟨i, by omega⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hN]
      have : ((2 * i : ℕ) : ℝ) ≤ (2 * n + 1) * s := hi ▸ hkle
      push_cast at this
      simp only [Fin.val_mk]
      linarith
    · by_contra hlt
      push Not at hlt
      rcases lt_or_eq_of_le hin with hin' | rfl
      · have hs' : s ≤ (2 * (i : ℝ) + 1) / (2 * n + 1) := by
          rw [le_div_iff₀ hN]
          have : (2 * n + 1) * s < ((2 * i : ℕ) : ℝ) + 1 := hi ▸ hklt
          push_cast at this
          linarith
        exact hbad ⟨i, hin'⟩ ((2 * (i : ℝ) + 1) / (2 * n + 1)) ⟨hs', hlt.le⟩
          (le_of_eq (by simp)) (by
            simp only [Fin.val_mk]
            exact div_le_div_of_nonneg_right (by linarith) hN.le)
      · simp only [Fin.val_mk] at hlt
        rw [div_self hN.ne'] at hlt
        linarith
  · by_cases hin : i < n
    · exfalso
      have hs1 : (2 * (i : ℝ) + 1) / (2 * n + 1) ≤ s := by
        rw [div_le_iff₀ hN]
        have : ((2 * i + 1 : ℕ) : ℝ) ≤ (2 * n + 1) * s := hi ▸ hkle
        push_cast at this
        linarith
      have hs2 : s ≤ (2 * (i : ℝ) + 2) / (2 * n + 1) := by
        rw [le_div_iff₀ hN]
        have : (2 * n + 1) * s < ((2 * i + 1 : ℕ) : ℝ) + 1 := hi ▸ hklt
        push_cast at this
        linarith
      exact hbad ⟨i, hin⟩ s ⟨le_rfl, hst⟩ (by simpa using hs1) (by simpa using hs2)
    · have hin' : i = n := by
        have : ((2 * i + 1 : ℕ) : ℝ) ≤ 2 * n + 1 := hi ▸ hkN
        have : (2 * i + 1 : ℕ) ≤ 2 * n + 1 := by exact_mod_cast this
        omega
      subst hin'
      have hs1 : 1 ≤ s := by
        have : ((2 * i + 1 : ℕ) : ℝ) ≤ (2 * i + 1) * s := hi ▸ hkle
        push_cast at this
        nlinarith
      refine ⟨Fin.last i, ?_, ?_⟩
      · rw [div_le_iff₀ hN]; simp only [Fin.val_last]; nlinarith
      · rw [le_div_iff₀ hN]; simp only [Fin.val_last]; nlinarith

/-- The affine slot map of original slot `i`. -/
def hybridSlotMap (c : FiniteHybridCode X n) (i : Fin (n + 1)) (τ : ℝ) : ℝ :=
  hybridStart c i + ((2 * n + 1) * τ - 2 * (i : ℝ)) * (hybridStop c i - hybridStart c i)

theorem hybridSlotMap_continuous (c : FiniteHybridCode X n) (i : Fin (n + 1)) :
    Continuous (hybridSlotMap c i) := by
  unfold hybridSlotMap; fun_prop

theorem hybridSlotMap_monotone {c : FiniteHybridCode X n} (hc : HybridIncidences c)
    (i : Fin (n + 1)) : Monotone (hybridSlotMap c i) := by
  intro a b hab
  unfold hybridSlotMap
  have := (hc.1 i).2.1
  have hN : (0 : ℝ) ≤ 2 * n + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hab hN]

/-- On an `S`-interval of the assembled path: the slot map, its range in
`[0, 1]`, and the transfer of the image to the original path. -/
theorem hybrid_interval_transfer {c : FiniteHybridCode X n} (hc : HybridIncidences c)
    {other : Fin n → Set X} (hconf : HybridConfined other c) {S : Set X}
    (hdisj : ∀ i, Disjoint (other i) S) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hS : MapsTo (IccExtend zero_le_one (hybridAssembled c)) (Icc s t) S) :
    ∃ i : Fin (n + 1),
      EqOn (IccExtend zero_le_one (hybridAssembled c))
        (IccExtend zero_le_one (hybridOriginal c) ∘ hybridSlotMap c i) (Icc s t) ∧
      0 ≤ hybridSlotMap c i s ∧ hybridSlotMap c i s ≤ hybridSlotMap c i t ∧
      hybridSlotMap c i t ≤ 1 ∧
      MapsTo (IccExtend zero_le_one (hybridOriginal c))
        (Icc (hybridSlotMap c i s) (hybridSlotMap c i t)) S := by
  obtain ⟨i, hi1, hi2⟩ := hybrid_slot_of_avoid hc hconf hdisj hs hst ht hS
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  have heq : EqOn (IccExtend zero_le_one (hybridAssembled c))
      (IccExtend zero_le_one (hybridOriginal c) ∘ hybridSlotMap c i) (Icc s t) :=
    fun τ hτ => hybrid_original_slot hc i (hi1.trans hτ.1) (hτ.2.trans hi2)
  have hmono := hybridSlotMap_monotone hc i
  have hstart := (hc.1 i).1
  have hstop := (hc.1 i).2.2
  have hss := (hc.1 i).2.1
  have hφs : 0 ≤ hybridSlotMap c i s := by
    unfold hybridSlotMap
    have : 0 ≤ (2 * n + 1) * s - 2 * (i : ℝ) := by rw [div_le_iff₀ hN] at hi1; linarith
    nlinarith
  have hφt : hybridSlotMap c i t ≤ 1 := by
    unfold hybridSlotMap
    have : (2 * n + 1) * t - 2 * (i : ℝ) ≤ 1 := by rw [le_div_iff₀ hN] at hi2; linarith
    have h0 : 0 ≤ hybridStop c i - hybridStart c i := by linarith
    nlinarith
  refine ⟨i, heq, hφs, hmono hst, hφt, ?_⟩
  intro r hr
  obtain ⟨τ, hτ, hτr⟩ := intermediate_value_Icc hst
    (hybridSlotMap_continuous c i).continuousOn hr
  rw [← hτr]
  have := heq hτ
  simp only [Function.comp_apply] at this
  rw [← this]
  exact hS hτ

/-- Weighted lengths of the assembled path on an original-slot interval are
those of the original path on the image interval. -/
theorem weightedLen_hybrid_eq {c : FiniteHybridCode X n} (hc : HybridIncidences c)
    (D : ExtMetric X) (w : X → ℝ) (i : Fin (n + 1)) {s t : ℝ} (hst : s ≤ t)
    (heq : EqOn (IccExtend zero_le_one (hybridAssembled c))
      (IccExtend zero_le_one (hybridOriginal c) ∘ hybridSlotMap c i) (Icc s t)) :
    D.weightedLen w (IccExtend zero_le_one (hybridAssembled c)) s t =
      D.weightedLen w (IccExtend zero_le_one (hybridOriginal c))
        (hybridSlotMap c i s) (hybridSlotMap c i t) := by
  have hcongr : D.weightedLen w (IccExtend zero_le_one (hybridAssembled c)) s t =
      D.weightedLen w (IccExtend zero_le_one (hybridOriginal c) ∘ hybridSlotMap c i) s t :=
    HigherDimLQGMetric.weightedLength_congr fun τ hτ => by
      simp only [Function.comp_apply]; rw [heq hτ]; rfl
  rw [hcongr]
  exact HigherDimLQGMetric.weightedLength_comp_monotoneOn (w := w ∘ D.val)
    (P := D.pt ∘ IccExtend zero_le_one (hybridOriginal c)) hst
    (hybridSlotMap_continuous c i).continuousOn ((hybridSlotMap_monotone hc i).monotoneOn _)

/-- Local span bounds transfer from the original to the assembled path. -/
theorem wSpan_hybrid {c : FiniteHybridCode X n} (hc : HybridIncidences c)
    {other : Fin n → Set X} (hconf : HybridConfined other c) {S : Set X}
    (hdisj : ∀ i, Disjoint (other i) S) (D : ExtMetric X) (w : X → ℝ) (A : ℝ)
    (h : WSpan D w S A (IccExtend zero_le_one (hybridOriginal c))) :
    WSpan D w S A (IccExtend zero_le_one (hybridAssembled c)) := by
  intro s t hs hst ht hS
  obtain ⟨i, heq, h0, hle, h1, hmaps⟩ := hybrid_interval_transfer hc hconf hdisj hs hst ht hS
  rw [weightedLen_hybrid_eq hc D w i hst heq]
  exact h _ _ h0 hle h1 hmaps

/-- Local metric continuity transfers from the original to the assembled path. -/
theorem wCurve_hybrid {c : FiniteHybridCode X n} (hc : HybridIncidences c)
    {other : Fin n → Set X} (hconf : HybridConfined other c) {S : Set X}
    (hdisj : ∀ i, Disjoint (other i) S) (D : ExtMetric X)
    (h : WCurve D S (IccExtend zero_le_one (hybridOriginal c))) :
    WCurve D S (IccExtend zero_le_one (hybridAssembled c)) := by
  intro s t hs hst ht hS
  obtain ⟨i, heq, h0, hle, h1, hmaps⟩ := hybrid_interval_transfer hc hconf hdisj hs hst ht hS
  refine ⟨hst, ?_⟩
  have hcomp : ContinuousOn (D.pt ∘ (IccExtend zero_le_one (hybridOriginal c)) ∘
      hybridSlotMap c i) (Icc s t) :=
    (h _ _ h0 hle h1 hmaps).2.comp (hybridSlotMap_continuous c i).continuousOn
      (fun τ hτ => ⟨hybridSlotMap_monotone hc i hτ.1, hybridSlotMap_monotone hc i hτ.2⟩)
  exact hcomp.congr fun τ hτ => by simp only [Function.comp_apply]; rw [heq hτ]; rfl

/-- An active interval of the assembled path inside `U`, a set missed by the
other regions, is an active interval of the original path. -/
theorem active_hybrid {c : FiniteHybridCode X n} (hc : HybridIncidences c)
    {other : Fin n → Set X} (hconf : HybridConfined other c) {U : Set X}
    (hdisj : ∀ i, Disjoint (other i) U) (D E : ExtMetric X) (w : X → ℝ) {b c1 : ℝ}
    (hb : 0 ≤ b) (h : ActiveInterval D E w U b c1 (IccExtend zero_le_one (hybridAssembled c))) :
    ActiveInterval D E w U b c1 (IccExtend zero_le_one (hybridOriginal c)) := by
  obtain ⟨s, t, hs, hst, ht, hU, hlarge, hratio⟩ := h
  obtain ⟨i, heq, h0, hle, h1, hmaps⟩ := hybrid_interval_transfer hc hconf hdisj hs hst.le ht hU
  have hlen := weightedLen_hybrid_eq hc D w i hst.le heq
  have hes := heq (left_mem_Icc.mpr hst.le)
  have het := heq (right_mem_Icc.mpr hst.le)
  simp only [Function.comp_apply] at hes het
  rw [hlen] at hlarge
  rw [hlen, hes, het] at hratio
  have hlt : hybridSlotMap c i s < hybridSlotMap c i t := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      rw [h] at hlarge
      simp only [ExtMetric.weightedLen, HigherDimLQGMetric.weightedLength_self] at hlarge
      exact (not_lt.mpr bot_le) hlarge
  exact ⟨_, _, h0, hlt, h1, hmaps, hlarge, hratio⟩

/-- The two endpoints of the assembled path are those of the original path. -/
theorem hybrid_endpoints {c : FiniteHybridCode X n} (hc : HybridIncidences c) :
    IccExtend zero_le_one (hybridAssembled c) 0 = IccExtend zero_le_one (hybridOriginal c) 0 ∧
    IccExtend zero_le_one (hybridAssembled c) 1 = IccExtend zero_le_one (hybridOriginal c) 1 := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  constructor
  · have := hybrid_original_slot hc 0 (τ := 0) (by simp) (by positivity)
    rw [this]
    congr 1
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, zero_mul, add_zero]
    exact hc.2.1
  · have := hybrid_original_slot hc (Fin.last n) (τ := 1)
      (by rw [div_le_iff₀ hN]; simp) (by rw [le_div_iff₀ hN]; simp)
    rw [this]
    congr 1
    simp only [Fin.val_last]
    rw [hc.2.2.1]
    ring

namespace WallCertificate

variable (cert : WallCertificate X)

/-- SV-17.16/21/22, hybrids: a valid certificate gives the hybrid obligation of
the local working event, for every finite hybrid whose inserted images lie in
other working regions missing `W` and `U` and whose original path is locally
admissible. -/
theorem localHybridObligation_of_valid {S : Type*} (Dm Em : S → LSCMetric X) (σ : S)
    (eligible : Set (X × X)) (hv : cert.Valid (Dm σ) (Em σ) eligible)
    (hwD : Continuous (cert.weight ∘ (Dm σ).toExtMetric.val))
    {B Bt : Set X} (hconstrB : cert.outerWall.constraint ⊆ B)
    (hleafB : ∀ i, closure (cert.leafOuter i) ⊆ B)
    (hcutB : ∀ R s, closure (cert.cutOuter R s) ⊆ B)
    (hbodyB : cert.body ⊆ B) (hLB : cert.L ⊆ B)
    {other : Fin n → Set X} (hotherW : ∀ i, Disjoint (other i) cert.W)
    (hotherU : ∀ i, Disjoint (other i) cert.U) (hb : 0 ≤ cert.b)
    (c : FiniteHybridCode X n)
    (hz : (σ, c) ∈ localHybridDomain Dm Em cert.weight B cert.W Bt cert.A other) :
    (σ, c) ∈ localHybridObligation Dm Em cert.weight cert.U cert.b cert.c1 cert.profile
      cert.buffers (ENNReal.ofReal cert.ε₀) (ENNReal.ofReal cert.rRest) := by
  obtain ⟨hinc, hconf, ⟨⟨hlocD, hbudget, h0, h1⟩, hlocE⟩, -⟩ := hz
  have hPo : Continuous (IccExtend zero_le_one (hybridOriginal c)) :=
    (hybridOriginal c).continuous.Icc_extend'
  have hpos : ∀ x, 0 < cert.weight x := fun x => Real.exp_pos _
  have hdisjS : ∀ i, Disjoint (other i) (cert.W ∩ B) :=
    fun i => (hotherW i).mono_right inter_subset_left
  have hspan := wSpan_hybrid hinc hconf hdisjS (Dm σ).toExtMetric cert.weight cert.A
    (wSpan_of_localBudget (Dm σ) cert.weight hwD hpos B cert.W cert.A _ hPo hlocD hbudget)
  have hcD := wCurve_hybrid hinc hconf hdisjS (Dm σ).toExtMetric
    (wCurve_of_localRectifiable (Dm σ) hPo hlocD)
  have hcE := wCurve_hybrid hinc hconf hdisjS (Em σ).toExtMetric
    (wCurve_of_localRectifiable (Em σ) hPo hlocE)
  obtain ⟨he0, he1⟩ := hybrid_endpoints hinc
  obtain ⟨hor, hgen⟩ := cert.pathClauses (Dm σ) (Em σ) eligible hv inter_subset_left
    (subset_inter cert.outer_constraint_W hconstrB)
    (fun i => subset_inter (cert.leafOuter_W i) (hleafB i))
    (fun R s => subset_inter (cert.cutOuter_W R s) (hcutB R s))
    (subset_inter cert.body_W hbodyB) (subset_inter cert.L_sub_W hLB) (hybridAssembled c)
    hcD hcE hspan (by rw [he0]; exact h0) (by rw [he1]; exact h1)
  refine ⟨?_, hgen⟩
  rcases hor with hact | hres
  · exact Or.inl (active_hybrid hinc hconf hotherU _ _ _ hb hact)
  · exact Or.inr hres

end WallCertificate

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.hybrid_slot_of_avoid
#print axioms PositiveQMetric.S17.hybrid_interval_transfer
#print axioms PositiveQMetric.S17.wSpan_hybrid
#print axioms PositiveQMetric.S17.wCurve_hybrid
#print axioms PositiveQMetric.S17.active_hybrid
#print axioms PositiveQMetric.S17.hybrid_endpoints
#print axioms PositiveQMetric.S17.WallCertificate.localHybridObligation_of_valid
