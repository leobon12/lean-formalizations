import StrongConfluence.UsaRange
import StrongConfluence.LatObservation

/-!
# High density of usable sites

* `good … S R M k ω`: the sites of level `k` all of whose incident horizontal edges, in both orientations, have cost `≤ M`.
* `eligible … S R M k ω`: good, vertical edge of cost `≤ M`, and all sites of level `k+1` within three lattice units of the child `2z` are good.
* **`usable_sites`**, **`clusterBound_tail`** (the form for the chaining: `Lat.ClusterBound` with the exterior of a finite set declared good), `card_boxSites_le` (at most `(2L+1)^d 2^{dk}` sites in a cube).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem StrongConfluence.Msh
open NonposCharge hiding cbox_mono isCompact_cbox
open HigherDimLFPP.DGZ (cbox obox latPt latPt_apply)
open HigherDimLFPP.Perc
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Usa

variable {d : ℕ}

/-! ### The sites in a cube -/

/-- the sites of level `k` in the cube `cbox y L` -/
def boxSites (k : ℕ) (y : Space d) (L : ℝ) : Finset (Zd d) := Fintype.piFinset fun i => Finset.Icc ⌈2 ^ k * (y i - L)⌉ ⌊2 ^ k * (y i + L)⌋

theorem mem_boxSites {k : ℕ} {y : Space d} {L : ℝ} {z : Zd d} : z ∈ boxSites k y L ↔ site k z ∈ cbox y L := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [boxSites, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  have h3 : (2 : ℝ) ^ k * site k z i = z i := by
    simp only [site, latPt_apply, coe_rad]; rw [← mul_assoc, ← mul_pow]; norm_num
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, ← h3, mul_le_mul_iff_right₀ h2, mul_le_mul_iff_right₀ h2, abs_le]
  constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith

theorem card_boxSites_le (k : ℕ) (y : Space d) {L : ℝ} (hL : 0 ≤ L) : ((boxSites k y L).card : ℝ) ≤ (2 * L + 1) ^ d * 2 ^ (d * k) := by
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  rw [boxSites, Fintype.card_piFinset, Nat.cast_prod, mul_comm d k, pow_mul, ← mul_pow]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rw [Int.card_Icc]
  have h3 := Int.floor_le (2 ^ k * (y i + L))
  have h4 := Int.le_ceil (2 ^ k * (y i - L))
  have h5 : (((⌊2 ^ k * (y i + L)⌋ + 1 - ⌈2 ^ k * (y i - L)⌉).toNat : ℤ) : ℝ) = max ((⌊2 ^ k * (y i + L)⌋ + 1 - ⌈2 ^ k * (y i - L)⌉ : ℤ) : ℝ) 0 := by rw [Int.toNat_eq_max]; push_cast; rfl
  rw [Int.cast_natCast] at h5
  rw [h5]
  refine max_le ?_ (by positivity)
  push_cast
  nlinarith

/-! ### The lists of tests -/

open Classical in
/-- the unit vectors `± e_i` -/
def units (d : ℕ) : Finset (Zd d) := (Fintype.piFinset fun _ => Finset.Icc (-1) 1).filter (LAdj 0)

theorem mem_units {e : Zd d} : e ∈ units d ↔ LAdj 0 e := by
  classical
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, h⟩⟩
  have := h.withinInf i
  rw [Pi.zero_apply, zero_sub, abs_neg, abs_le] at this
  exact Finset.mem_Icc.2 this

open Classical in
/-- the horizontal edges at the site `2^i z + a` of level `k + i`, both orientations -/
def goodT (i : ℕ) (a : Zd d) : Finset (Tst d) := (units d).image (fun e => (i, a, 0, e)) ∪ (units d).image fun e => (i, a + e, 0, -e)

open Classical in
/-- the tests for "eligible" -/
def eligT (d : ℕ) : Finset (Tst d) := insert (0, 0, 1, 0) (goodT 0 0 ∪ (Fintype.piFinset fun _ => Finset.Icc (-3) 3).biUnion (goodT 1))

theorem ch_add (i : ℕ) (z a e : Zd d) : ch i z (a + e) = ch i z a + e := funext fun l => by simp [ch, add_assoc]
theorem ch_zero (z e : Zd d) : ch 0 z e = z + e := funext fun l => by simp [ch]

theorem lAdj_sub {z w : Zd d} : LAdj 0 (w - z) ↔ LAdj z w := by
  unfold LAdj
  refine Eq.congr (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [Pi.zero_apply, Pi.sub_apply]; congr 1; ring

variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-! ### Usable, good, eligible -/

/-- **good**: all incident horizontal edges, in both orientations, are usable (cost `≤ M`) -/
def good (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R M : ℝ) (k : ℕ) (ω : Ω) : Set (Zd d) :=
  {z | ∀ w, LAdj z w → hcost ξ q ρ D S R k z w ω ≤ ENNReal.ofReal M ∧ hcost ξ q ρ D S R k w z ω ≤ ENNReal.ofReal M}

/-- **eligible**: good, the vertical edge is usable, and all sites of level `k+1` within three lattice units of the child are good -/
def eligible (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R M : ℝ) (k : ℕ) (ω : Ω) : Set (Zd d) :=
  {z | z ∈ good ξ q ρ D S R M k ω ∧ vcost ξ q ρ D S R k z ω ≤ ENNReal.ofReal M ∧ ∀ w, WithinInf 3 w ((2 : ℤ) • z) → w ∈ good ξ q ρ D S R M (k + 1) ω}

theorem eligible_subset (S : Setup K P) (R M : ℝ) (k : ℕ) (ω : Ω) : eligible ξ q ρ D S R M k ω ⊆ good ξ q ρ D S R M k ω := fun _ h => h.1

/-- the child of an eligible site and its neighbours are good: the hypothesis of `Lat.two_smul_mem_infComp` -/
theorem eligible_child (S : Setup K P) {R M : ℝ} {k : ℕ} {ω : Ω} {z : Zd d} (hz : z ∈ eligible ξ q ρ D S R M k ω) :
    (2 : ℤ) • z ∈ good ξ q ρ D S R M (k + 1) ω ∧ ∀ w, LAdj ((2 : ℤ) • z) w → w ∈ good ξ q ρ D S R M (k + 1) ω :=
  ⟨hz.2.2 _ (withinInf_refl (by norm_num) _), fun w hw => hz.2.2 w (hw.withinInf.symm.mono (by norm_num))⟩

theorem not_good_iff (S : Setup K P) (R M : ℝ) (k i : ℕ) (z a : Zd d) (ω : Ω) : ch i z a ∉ good ξ q ρ D S R M (k + i) ω ↔ ∃ τ ∈ goodT i a, ENNReal.ofReal M < tcost ξ q ρ D S R k z τ ω := by
  classical
  have h1 : ∀ e, tcost ξ q ρ D S R k z (i, a, 0, e) ω = hcost ξ q ρ D S R (k + i) (ch i z a) (ch i z a + e) ω := fun e => by
    change ecost ξ q ρ D S R (k + i) (ch i z a) 0 (ch 0 (ch i z a) e) ω = _; rw [ch_zero]; rfl
  have h2 : ∀ e, tcost ξ q ρ D S R k z (i, a + e, 0, -e) ω = hcost ξ q ρ D S R (k + i) (ch i z a + e) (ch i z a) ω := fun e => by
    change ecost ξ q ρ D S R (k + i) (ch i z (a + e)) 0 (ch 0 (ch i z (a + e)) (-e)) ω = _; rw [ch_zero, ch_add, add_neg_cancel_right]; rfl
  constructor
  · intro h
    simp only [good, mem_ofPred_eq, not_forall] at h
    obtain ⟨w, hw, h⟩ := h
    have he : w - ch i z a ∈ units d := mem_units.2 (lAdj_sub.2 hw)
    rcases not_and_or.1 h with h | h
    · refine ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he), ?_⟩
      rw [h1, add_sub_cancel]; exact not_le.1 h
    · refine ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), ?_⟩
      rw [h2, add_sub_cancel]; exact not_le.1 h
  · rintro ⟨τ, hτ, h⟩ hg
    have hu : ∀ e ∈ units d, LAdj (ch i z a) (ch i z a + e) := fun e he => lAdj_sub.1 (by rw [add_sub_cancel_left]; exact mem_units.1 he)
    rcases Finset.mem_union.1 hτ with hτ | hτ <;> obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hτ
    · rw [h1] at h; exact (hg _ (hu e he)).1.not_gt h
    · rw [h2] at h; exact (hg _ (hu e he)).2.not_gt h

theorem compl_good (S : Setup K P) (R M : ℝ) (k : ℕ) (ω : Ω) : (good ξ q ρ D S R M k ω)ᶜ = failing ξ q ρ D S R M (goodT 0 0) k ω := by
  ext z
  have h := not_good_iff (ξ := ξ) (q := q) (ρ := ρ) (D := D) S R M k 0 z 0 ω
  rw [ch_zero, add_zero z] at h
  exact h

theorem compl_eligible (S : Setup K P) (R M : ℝ) (k : ℕ) (ω : Ω) : (eligible ξ q ρ D S R M k ω)ᶜ = failing ξ q ρ D S R M (eligT d) k ω := by
  classical
  ext z
  have h0 : z ∉ good ξ q ρ D S R M k ω ↔ ∃ τ ∈ goodT 0 0, ENNReal.ofReal M < tcost ξ q ρ D S R k z τ ω := Set.ext_iff.1 (compl_good S R M k ω) z
  have hv : tcost ξ q ρ D S R k z (0, 0, 1, 0) ω = vcost ξ q ρ D S R k z ω := by
    change ecost ξ q ρ D S R k (ch 0 z 0) 1 (ch 1 (ch 0 z 0) 0) ω = ecost ξ q ρ D S R k z 1 (fun i => 2 * z i) ω
    rw [ch_zero, add_zero]; congr 1; funext i; simp [ch]
  have hc : ∀ w, ch 1 z (w - (2 : ℤ) • z) = w := fun w => funext fun i => by simp [ch]
  simp only [mem_compl_iff, eligible, failing, eligT, mem_ofPred_eq, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · intro h
    by_cases h1 : z ∈ good ξ q ρ D S R M k ω
    · by_cases h2 : vcost ξ q ρ D S R k z ω ≤ ENNReal.ofReal M
      · have h3 : ∃ w, WithinInf 3 w ((2 : ℤ) • z) ∧ w ∉ good ξ q ρ D S R M (k + 1) ω := by
          by_contra h4; push Not at h4; exact h ⟨h1, h2, h4⟩
        obtain ⟨w, hw, h3⟩ := h3
        rw [← hc w] at h3
        obtain ⟨τ, hτ, h4⟩ := (not_good_iff S R M k 1 z _ ω).1 h3
        exact ⟨τ, Or.inr (Or.inr ⟨_, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hw i)), hτ⟩), h4⟩
      · exact ⟨_, Or.inl rfl, by rw [hv]; exact not_le.1 h2⟩
    · obtain ⟨τ, hτ, h2⟩ := h0.1 h1
      exact ⟨τ, Or.inr (Or.inl hτ), h2⟩
  · rintro ⟨τ, rfl | hτ | ⟨a, ha, hτ⟩, h⟩ ⟨h1, h2, h3⟩
    · rw [hv] at h; exact h2.not_gt h
    · exact h0.2 ⟨τ, hτ, h⟩ h1
    · refine (not_good_iff S R M k 1 z a ω).2 ⟨τ, hτ, h⟩ (h3 _ fun i => ?_)
      have h4 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 ha i)
      have h5 : ch 1 z a i - ((2 : ℤ) • z) i = a i := by simp [ch]
      rw [h5]; exact abs_le.2 h4

/-! ### The density of usable sites -/

variable (K) in
/-- both labelings, one site -/
theorem site_tail (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (κ : ℝ) : ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k m : ℕ) (x : Zd d),
    P {ω | ∃ C : Set (Zd d), x ∈ C ∧ ConnIn C SAdj ∧ (m : ℕ∞) ≤ C.encard ∧ C ⊆ (good ξ q ρ D S R M k ω)ᶜ} ≤ ENNReal.ofReal (Real.exp (-κ * m)) ∧
    P {ω | ∃ C : Set (Zd d), x ∈ C ∧ ConnIn C SAdj ∧ (m : ℕ∞) ≤ C.encard ∧ C ⊆ (eligible ξ q ρ D S R M k ω)ᶜ} ≤ ENNReal.ofReal (Real.exp (-κ * m)) := by
  obtain ⟨R₁, h1⟩ := tests_tail (ρ := ρ) K hd hD (goodT 0 0) κ
  obtain ⟨R₂, h2⟩ := tests_tail (ρ := ρ) K hd hD (eligT d) κ
  refine ⟨max R₁ R₂, fun R hR => ?_⟩
  obtain ⟨M₁, h3⟩ := h1 R ((le_max_left _ _).trans hR)
  obtain ⟨M₂, h4⟩ := h2 R ((le_max_right _ _).trans hR)
  refine ⟨max M₁ M₂, fun M hM Ω _ P S k m x => ?_⟩
  simp only [compl_good, compl_eligible]
  exact ⟨h3 M ((le_max_left _ _).trans hM) S k m x, h4 M ((le_max_right _ _).trans hM) S k m x⟩

omit [NeZero d] in
/-- the union bound over the sites of a finite set -/
theorem union_tail {F : Ω → Set (Zd d)} {ε : ℝ≥0∞} {m : ℕ} (h : ∀ x, P {ω | ∃ C : Set (Zd d), x ∈ C ∧ ConnIn C SAdj ∧ (m : ℕ∞) ≤ C.encard ∧ C ⊆ F ω} ≤ ε) (A : Finset (Zd d)) :
    P {ω | ∃ C : Set (Zd d), (∃ x ∈ A, x ∈ C) ∧ ConnIn C SAdj ∧ (m : ℕ∞) ≤ C.encard ∧ C ⊆ F ω} ≤ A.card * ε := by
  refine (measure_mono fun ω hω => ?_).trans ((measure_biUnion_finset_le A _).trans ((Finset.sum_le_card_nsmul _ _ ε fun x _ => h x).trans_eq (nsmul_eq_mul _ _)))
  obtain ⟨C, ⟨x, hx, hxC⟩, h1⟩ := hω
  exact mem_iUnion₂.2 ⟨x, hx, C, hxC, h1⟩

omit [NeZero d] in
theorem card_mul_le (k m : ℕ) (y : Space d) {L : ℝ} (hL : 0 ≤ L) (κ : ℝ) : ((boxSites k y L).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-κ * m)) ≤ ENNReal.ofReal ((2 * L + 1) ^ d * 2 ^ (d * k) * Real.exp (-κ * m)) := by
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (card_boxSites_le k y hL)) _

variable (K) in
/-- **High density of usable sites.** For every rate `κ`, for `R ≥ R₀` and `M ≥ M₀(R)`: at every level `k`, the probability of a `∗`-connected set of at least `m` sites which are not good (not eligible) and which meets the
cube `cbox y L` is at most `(2L+1)^d 2^{dk} e^{-κm}`. -/
theorem usable_sites (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (κ : ℝ) : ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k m : ℕ) (y : Space d) (L : ℝ), 0 ≤ L →
    P {ω | ∃ C : Set (Zd d), (∃ z ∈ C, site k z ∈ cbox y L) ∧ ConnIn C SAdj ∧ (m : ℕ∞) ≤ C.encard ∧ C ⊆ (good ξ q ρ D S R M k ω)ᶜ} ≤ ENNReal.ofReal ((2 * L + 1) ^ d * 2 ^ (d * k) * Real.exp (-κ * m)) ∧
    P {ω | ∃ C : Set (Zd d), (∃ z ∈ C, site k z ∈ cbox y L) ∧ ConnIn C SAdj ∧ (m : ℕ∞) ≤ C.encard ∧ C ⊆ (eligible ξ q ρ D S R M k ω)ᶜ} ≤ ENNReal.ofReal ((2 * L + 1) ^ d * 2 ^ (d * k) * Real.exp (-κ * m)) := by
  obtain ⟨R₀, h⟩ := site_tail (ρ := ρ) K hd hD κ
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨M₀, h⟩ := h R hR
  refine ⟨M₀, fun M hM Ω _ P S k m y L hL => ?_⟩
  have e : ∀ C : Set (Zd d), (∃ z ∈ C, site k z ∈ cbox y L) ↔ ∃ x ∈ boxSites k y L, x ∈ C := fun C => exists_congr fun z => by rw [mem_boxSites, and_comm]
  simp only [e]
  exact ⟨(union_tail (fun x => (h M hM S k m x).1) _).trans (card_mul_le k m y hL κ), (union_tail (fun x => (h M hM S k m x).2) _).trans (card_mul_le k m y hL κ)⟩

omit [NeZero d] in
/-- a cluster which is too large, the exterior of `A` declared good -/
theorem exists_large_cluster {O : Set (Zd d)} {A : Finset (Zd d)} {n : ℕ} (h : ¬ Lat.ClusterBound (O ∪ (A : Set (Zd d))ᶜ) n) : ∃ C : Set (Zd d), (∃ x ∈ A, x ∈ C) ∧ ConnIn C SAdj ∧ ((n + 1 : ℕ) : ℕ∞) ≤ C.encard ∧ C ⊆ Oᶜ := by
  simp only [Lat.ClusterBound, not_forall, not_le] at h
  obtain ⟨C, ⟨⟨x, hx⟩, h2, h3, -⟩, h4⟩ := h
  rw [compl_union, compl_compl] at h2
  refine ⟨C, ⟨x, (h2 hx).2, hx⟩, h3, ?_, fun z hz => (h2 hz).1⟩
  rw [← (A.finite_toSet.subset fun z hz => (h2 hz).2).cast_ncard_eq]
  exact_mod_cast h4

variable (K) in
/-- **The form for the chaining**: outside an event of probability `≤ (2L+1)^d 2^{dk} e^{-κ(n+1)}`, all bad `∗`-clusters of the labeling have at most `n` vertices; the exterior of the testing cube `cbox y L` is declared good (eligible). -/
theorem clusterBound_tail (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (κ : ℝ) : ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k n : ℕ) (y : Space d) (L : ℝ), 0 ≤ L →
    P {ω | ¬ Lat.ClusterBound (good ξ q ρ D S R M k ω ∪ (boxSites k y L : Set (Zd d))ᶜ) n} ≤ ENNReal.ofReal ((2 * L + 1) ^ d * 2 ^ (d * k) * Real.exp (-κ * (n + 1 : ℕ))) ∧
    P {ω | ¬ Lat.ClusterBound (eligible ξ q ρ D S R M k ω ∪ (boxSites k y L : Set (Zd d))ᶜ) n} ≤ ENNReal.ofReal ((2 * L + 1) ^ d * 2 ^ (d * k) * Real.exp (-κ * (n + 1 : ℕ))) := by
  obtain ⟨R₀, h⟩ := site_tail (ρ := ρ) K hd hD κ
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨M₀, h⟩ := h R hR
  refine ⟨M₀, fun M hM Ω _ P S k n y L hL => ?_⟩
  constructor
  · exact (measure_mono fun ω hω => exists_large_cluster hω).trans ((union_tail (fun x => (h M hM S k (n + 1) x).1) _).trans (card_mul_le k (n + 1) y hL κ))
  · exact (measure_mono fun ω hω => exists_large_cluster hω).trans ((union_tail (fun x => (h M hM S k (n + 1) x).2) _).trans (card_mul_le k (n + 1) y hL κ))

omit [NeZero d] in
/-- the exterior is cofinite: the hypothesis `Oᶜ.Finite` of `LatObservation` -/
theorem finite_compl_union (O : Set (Zd d)) (A : Finset (Zd d)) : (O ∪ (A : Set (Zd d))ᶜ)ᶜ.Finite := by
  rw [compl_union, compl_compl]; exact A.finite_toSet.subset inter_subset_right

end StrongConfluence.Usa
