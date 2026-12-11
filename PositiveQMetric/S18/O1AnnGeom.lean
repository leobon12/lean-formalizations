import PositiveQMetric.S18.O1FamPair
import PositiveQMetric.S18.T18O10Shell

/-!
# O1-Ann, part 1: a successful annulus from finitely many local clauses (deterministic)

Lemma 13.23's successful annulus (`O1AnnSucc`, `S18/O1CertSSplit.lean`) at centre `c`, radius `ρ`, unit `s`
follows deterministically from three kinds of clauses, all about the metric `A` inside the working set
`o1Work c ρ` (`ρ/2 < |· − c|_∞ < 3ρ`):

* **crossing**: `MiddleShellLowerCrossing A c ρ (a·s)` — every pair of points on the two levels `ρ`, `2ρ` is at
  `A`-distance `≥ a·s`; hence every crossing arm has length `≥ a·s`;
* **small all-arm shells covering the middle sphere** `|· − c|_∞ = 3ρ/2`: every point `y` of it lies in the hole
  of a shell `i` (Proposition 11.2's all-arm property `S15.AllArmAnnulus`, connector constant `C`) whose outer
  set misses both levels and whose buffer lies in the working set; the shell carries a reference point `qs i` in
  its hole, joined to a fixed hub (outside the shell) inside the working set at cost `≤ M·s`;
* **anchor routes**: every anchor is joined to the hub inside the working set at cost `≤ M·s`.

Route for the connector: an arm `P` meets the middle sphere at some `y = P t₀` (intermediate values, Euclidean
continuity from `Continuous A.val`); the sub-arm `P|[t₀, b]` and the reference arm `R` (a curve from `qs i` to
the hub) both cross the small shell `i`, so the all-arm connector joins them at cost `≤ C (len P + len R)`; then
`R` leads to the hub and the anchor route to the anchor. Constants: `C₀ = C + 1`, `H = C(M + 1) + 2M + 2`.

No singular point is touched: arms have finite length and the hub and anchors are fixed points whose routes are
hypotheses (the probability of the clauses is O1-Ann's later files).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

/-! ## §1. `pairInternal` helpers -/

section Pair

variable {X : Type*}

theorem o1ann_pi_eq (A : ExtMetric X) {U : Set X} {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    S19.pairInternal A U x y = A.internal U (⟨x, hx⟩, ⟨y, hy⟩) := by
  unfold S19.pairInternal
  split_ifs with h
  · rfl
  · exact absurd ⟨hx, hy⟩ h

theorem o1ann_pi_triangle (A : ExtMetric X) {U : Set X} {x y z : X} (hx : x ∈ U) (hy : y ∈ U)
    (hz : z ∈ U) : S19.pairInternal A U x z ≤ S19.pairInternal A U x y + S19.pairInternal A U y z := by
  rw [o1ann_pi_eq A hx hz, o1ann_pi_eq A hx hy, o1ann_pi_eq A hy hz]
  exact A.internal_triangle U _ _ _

theorem o1ann_pi_le_len (A : ExtMetric X) {U : Set X} {P : ℝ → X} {a b : ℝ} (hP : A.IsCurve P a b)
    (hU : MapsTo P (Icc a b) U) : S19.pairInternal A U (P a) (P b) ≤ A.len P a b := by
  rw [o1ann_pi_eq A (hU (left_mem_Icc.mpr hP.1)) (hU (right_mem_Icc.mpr hP.1))]
  exact A.internal_le_len U hP hU

theorem o1ann_pi_anti (A : ExtMetric X) {K U : Set X} (hKU : K ⊆ U) (x y : X) :
    S19.pairInternal A U x y ≤ S19.pairInternal A K x y := by
  by_cases h : x ∈ K ∧ y ∈ K
  · rw [o1ann_pi_eq A h.1 h.2, o1ann_pi_eq A (hKU h.1) (hKU h.2)]
    exact A.internal_anti hKU ⟨x, h.1⟩ ⟨y, h.2⟩
  · unfold S19.pairInternal
    split_ifs <;> exact le_top

theorem o1ann_pi_comm (A : ExtMetric X) (U : Set X) (x y : X) :
    S19.pairInternal A U x y = S19.pairInternal A U y x :=
  S19.pairInternal_comm A U x y

theorem o1ann_mem_of_pi_ne_top (A : ExtMetric X) {U : Set X} {x y : X}
    (h : S19.pairInternal A U x y ≠ ∞) : x ∈ U ∧ y ∈ U := by
  by_contra hn
  unfold S19.pairInternal at h
  split_ifs at h
  exact h rfl

/-- A pair internal distance below `B` is realized by a curve inside the set of length `< B`. -/
theorem o1ann_curve_of_pi_lt (A : ExtMetric X) {U : Set X} {x y : X} {B : ℝ≥0∞}
    (h : S19.pairInternal A U x y < B) :
    ∃ (R : ℝ → X) (e f : ℝ), A.IsCurve R e f ∧ MapsTo R (Icc e f) U ∧ R e = x ∧ R f = y ∧
      A.len R e f < B := by
  have hm := o1ann_mem_of_pi_ne_top A (ne_top_of_lt h)
  rw [o1ann_pi_eq A hm.1 hm.2] at h
  exact exists_constrained_curve_lt A U _ h

end Pair

/-! ## §2. Geometry of the working set -/

section Work

variable {d : ℕ}

theorem o1ann_band_subset_work {c : Space d} {ρ : ℝ} (hρ : 0 < ρ) :
    {v : Space d | ρ ≤ cubicalRadius (v - c) ∧ cubicalRadius (v - c) ≤ 2 * ρ} ⊆ o1Work c ρ :=
  fun _ hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩

end Work

/-! ## §3. The deterministic success lemma -/

/-- **One small shell of the cover** at the middle-sphere point `y`: `y` is in its hole, its outer set misses
both levels of the band, its buffer lies in the working set, it has the all-arm property with constant `C`, and
its reference point is joined to the hub inside the working set at cost `≤ M·s`. -/
def O1AnnShellAt {d : ℕ} (A : ExtMetric (Space d)) (c : Space d) (ρ s C M : ℝ) (hub y : Space d)
    (hole outer W : Set (Space d)) (q : Space d) : Prop :=
  y ∈ hole ∧
    (∀ v : Space d, (cubicalRadius (v - c) = ρ ∨ cubicalRadius (v - c) = 2 * ρ) → v ∉ outer) ∧
    W ⊆ o1Work c ρ ∧ S15.AllArmAnnulus A hole outer W univ C ∧ q ∈ hole ∧ hub ∉ outer ∧
    S19.pairInternal A (o1Work c ρ) q hub ≤ ENNReal.ofReal (M * s)

/-- **The deterministic success lemma.** Crossing clause, a cover of the middle sphere by small all-arm shells
with reference routes to a hub, and anchor routes to the hub give a successful annulus with `C₀ = C + 1`,
`H = C(M+1) + 2M + 2`. -/
theorem o1ann_succ_of_clauses {d : ℕ} (A : ExtMetric (Space d)) (hval : Continuous A.val)
    {c : Space d} {ρ s a C M : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {Anc : Set (Space d)} {hub : Space d}
    (hcross : MiddleShellLowerCrossing A c ρ (a * s))
    (hcov : ∀ y : Space d, cubicalRadius (y - c) = 3 / 2 * ρ →
      ∃ (hole outer W : Set (Space d)) (q : Space d), O1AnnShellAt A c ρ s C M hub y hole outer W q)
    (hanc : ∀ q ∈ Anc, S19.pairInternal A (o1Work c ρ) q hub ≤ ENNReal.ofReal (M * s)) :
    O1AnnSucc A c ρ Anc s a (C + 1) (C * (M + 1) + 2 * M + 2) := by
  set U := o1Work c ρ with hU
  set H : ℝ := C * (M + 1) + 2 * M + 2 with hH
  have hMs : 0 ≤ M * s := mul_nonneg hM hs.le
  -- membership of anchors and hub
  have hancU : ∀ q ∈ Anc, q ∈ U ∧ hub ∈ U := fun q hq =>
    o1ann_mem_of_pi_ne_top A (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hanc q hq))
  refine ⟨?_, ?_, ?_⟩
  · -- crossing test
    intro P a' b' hP
    obtain ⟨hcur, -, -, hends⟩ := hP
    have hle := A.le_len P hcur.1
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hcross (P a') (P b') h1 h2).trans hle
    · rw [A.comm] at hle
      exact (hcross (P b') (P a') h1 h2).trans hle
  · -- anchored core through the hub
    intro q hq q' hq'
    obtain ⟨hqU, hubU⟩ := hancU q hq
    obtain ⟨hq'U, -⟩ := hancU q' hq'
    refine o1fam_route_of_pairInternal A subset_rfl (lt_of_le_of_lt
      (o1ann_pi_triangle A hqU hubU hq'U) ?_)
    rw [o1ann_pi_comm A U hub q']
    calc S19.pairInternal A U q hub + S19.pairInternal A U q' hub
        ≤ ENNReal.ofReal (M * s) + ENNReal.ofReal (M * s) := add_le_add (hanc q hq) (hanc q' hq')
      _ = ENNReal.ofReal (2 * M * s) := by rw [← ENNReal.ofReal_add hMs hMs]; ring_nf
      _ < ENNReal.ofReal (H * s) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          have : 2 * M < H := by rw [hH]; nlinarith
          nlinarith
  · -- the connector
    intro P a' b' hP q hq
    obtain ⟨hcur, hfin, hmaps, hends⟩ := hP
    obtain ⟨hqU, hubU⟩ := hancU q hq
    have hPc : ContinuousOn P (Icc a' b') := hval.comp_continuousOn hcur.2
    -- the arm meets the middle sphere
    have hlev : ∀ t ∈ ({a', b'} : Set ℝ),
        cubicalRadius (P t - c) = ρ ∨ cubicalRadius (P t - c) = 2 * ρ := by
      intro t ht
      rcases ht with rfl | rfl <;> rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · exact Or.inr h2
      · exact Or.inl h1
    have hf : ContinuousOn (fun t => cubicalRadius (P t - c)) (Icc a' b') :=
      (continuous_cubicalRadius.comp (continuous_id.sub continuous_const)).comp_continuousOn hPc
    obtain ⟨t₀, ht₀, hmid⟩ : ∃ t₀ ∈ Icc a' b', cubicalRadius (P t₀ - c) = 3 / 2 * ρ := by
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hsub := intermediate_value_Icc hcur.1 hf
        have hm : 3 / 2 * ρ ∈ Icc (cubicalRadius (P a' - c)) (cubicalRadius (P b' - c)) := by
          rw [h1, h2]; constructor <;> linarith
        obtain ⟨t, ht, hte⟩ := hsub hm
        exact ⟨t, ht, hte⟩
      · have hsub := intermediate_value_Icc' hcur.1 hf
        have hm : 3 / 2 * ρ ∈ Icc (cubicalRadius (P b' - c)) (cubicalRadius (P a' - c)) := by
          rw [h1, h2]; constructor <;> linarith
        obtain ⟨t, ht, hte⟩ := hsub hm
        exact ⟨t, ht, hte⟩
    obtain ⟨hole, outer, W, qs, hy, hlevO, hWU, hall, hqs, hhub, hqroute⟩ := hcov (P t₀) hmid
    -- the reference arm
    have hqlt : S19.pairInternal A U qs hub < ENNReal.ofReal ((M + 1) * s) :=
      lt_of_le_of_lt hqroute ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith))
    obtain ⟨R, e, f, hR, hRU, hRe, hRf, hRlen⟩ := o1ann_curve_of_pi_lt A hqlt
    have hRc : ContinuousOn R (Icc e f) := hval.comp_continuousOn hR.2
    have hRfin : A.len R e f < ∞ := lt_of_lt_of_le hRlen le_top
    -- the sub-arm `P|[t₀, b']`
    have hsub : Icc t₀ b' ⊆ Icc a' b' := Icc_subset_Icc ht₀.1 le_rfl
    have hP' : A.IsCurve P t₀ b' := ⟨ht₀.2, hcur.2.mono hsub⟩
    have hlenP' : A.len P t₀ b' ≤ A.len P a' b' := by
      rw [← A.len_add P ht₀.1 ht₀.2]
      exact le_add_self
    have hP'fin : A.len P t₀ b' < ∞ := lt_of_le_of_lt hlenP' hfin
    have hb'out : P b' ∉ outer := hlevO _ (hlev b' (Or.inr rfl))
    obtain ⟨u, hu, v, hv, γ, e₁, f₁, hγ, hγW, hγe, hγf, hγlen⟩ :=
      hall P R t₀ b' e f hP' hR (hPc.mono hsub) hRc hP'fin hRfin (mapsTo_univ _ _)
        (mapsTo_univ _ _) hy hb'out (hRe ▸ hqs) (hRf ▸ hhub)
    have hγU : MapsTo γ (Icc e₁ f₁) U := fun t ht => hWU (hγW ht).1
    -- three legs
    have hPu : P u ∈ U := by
      have := hγU (left_mem_Icc.mpr hγ.1)
      rwa [hγe] at this
    have hRv : R v ∈ U := hRU hv
    have leg1 : S19.pairInternal A U (P u) (R v) ≤
        ENNReal.ofReal C * (A.len P t₀ b' + A.len R e f) := by
      have := o1ann_pi_le_len A hγ hγU
      rw [hγe, hγf] at this
      exact this.trans hγlen
    have leg2 : S19.pairInternal A U (R v) hub ≤ A.len R e f := by
      have hRv' : A.IsCurve R v f := ⟨hv.2, hR.2.mono (Icc_subset_Icc hv.1 le_rfl)⟩
      have := o1ann_pi_le_len A hRv' (hRU.mono_left (Icc_subset_Icc hv.1 le_rfl))
      rw [hRf] at this
      refine this.trans ?_
      rw [← A.len_add R hv.1 hv.2]
      exact le_add_self
    have leg3 : S19.pairInternal A U hub q ≤ ENNReal.ofReal (M * s) := by
      rw [o1ann_pi_comm]; exact hanc q hq
    refine ⟨u, hsub hu, o1fam_route_of_pairInternal A subset_rfl ?_⟩
    have htri := (o1ann_pi_triangle A hPu hubU hqU).trans
      (add_le_add (o1ann_pi_triangle A hPu hRv hubU) le_rfl)
    refine lt_of_le_of_lt htri ?_
    -- arithmetic
    set LP := A.len P a' b' with hLP
    set LR := A.len R e f with hLR
    have hLRle : LR ≤ ENNReal.ofReal ((M + 1) * s) := hRlen.le
    have hLPne : LP ≠ ∞ := hfin.ne
    calc S19.pairInternal A U (P u) (R v) + S19.pairInternal A U (R v) hub +
          S19.pairInternal A U hub q
        ≤ ENNReal.ofReal C * (LP + LR) + LR + ENNReal.ofReal (M * s) := by
          gcongr
          exact leg1.trans (by gcongr)
      _ ≤ ENNReal.ofReal C * LP + (ENNReal.ofReal C * ENNReal.ofReal ((M + 1) * s) +
            ENNReal.ofReal ((M + 1) * s) + ENNReal.ofReal (M * s)) := by
          rw [mul_add]
          have h1 : ENNReal.ofReal C * LR ≤ ENNReal.ofReal C * ENNReal.ofReal ((M + 1) * s) := by
            gcongr
          calc ENNReal.ofReal C * LP + ENNReal.ofReal C * LR + LR + ENNReal.ofReal (M * s)
              ≤ ENNReal.ofReal C * LP + ENNReal.ofReal C * ENNReal.ofReal ((M + 1) * s) +
                  ENNReal.ofReal ((M + 1) * s) + ENNReal.ofReal (M * s) := by gcongr
            _ = _ := by ring
      _ < ENNReal.ofReal (C + 1) * LP + ENNReal.ofReal (H * s) := by
          refine ENNReal.add_lt_add_of_le_of_lt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLPne)
            (by gcongr; linarith) ?_
          have hM1 : 0 ≤ (M + 1) * s := by positivity
          rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) hM1,
            ← ENNReal.ofReal_add (by positivity) hMs, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          rw [hH]
          nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.o1ann_succ_of_clauses
