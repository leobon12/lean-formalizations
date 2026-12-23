import NonposCharge.Proofs.S08Con
import NonposCharge.Proofs.S05MtaClu
import NonposCharge.Checks.S05

/-!
# Proposition 5.8 (`prop:core`), first part: the graph for one outcome

Chains with small steps inside a connected set, and the union of the routes from one mesh point to all others.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S05Cor

open Sha NonposCharge.Proofs.Con

variable {d : ℕ}

theorem convex_lcube (s : ℝ) (v : Zd d) : Convex ℝ (lcube s v) := by
  intro x hx y hy a b ha hb hab i
  have h1 := hx i; have h2 := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have e : ∀ c : ℝ, c = a * c + b * c := fun c => by rw [← add_mul, hab, one_mul]
  constructor
  · rw [e (s * v i)]; nlinarith [mul_le_mul_of_nonneg_left h1.1 ha, mul_le_mul_of_nonneg_left h2.1 hb]
  · rw [e (s * (v i + 1))]; nlinarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb]

/-- Two points of a connected set in `C_R(0)` are joined by a chain in the set with steps of size at most `4s` and at most `2(3(R+1)/s)^d` steps. -/
theorem exists_core_chain {A : Set (Space d)} (hA : IsPreconnected A) {R s : ℝ} (hR : 1 ≤ R) (hAR : A ⊆ cbox 0 R) (hs : 0 < s) (hs1 : s ≤ 1)
    {x x' : Space d} (hx : x ∈ A) (hx' : x' ∈ A) :
    ∃ (n : ℕ) (z : ℕ → Space d), (n : ℝ) ≤ 2 * (3 * (R + 1) / s) ^ d ∧ z 0 = x ∧ z n = x' ∧ (∀ a, z a ∈ A) ∧
      ∀ a i, |z a i - z (a + 1) i| ≤ 4 * s := by
  classical
  set m := ⌈(R + 1) / s⌉₊ with hm
  set F : Finset (Zd d) := (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(m : ℤ)) m).filter fun v => (lcube s v ∩ A).Nonempty with hF
  have hFA : ∀ v ∈ F, (lcube s v ∩ A).Nonempty := fun v hv => (Finset.mem_filter.1 hv).2
  have hsubR : (⋃ v ∈ F, lcube s v) ⊆ cbox 0 (R + 1) := fun y hy i => by
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hy
    obtain ⟨c, hc, hcA⟩ := hFA v hv
    have h1 := hAR hcA i
    have h2 := hc i
    have h3 := hyv i
    rw [PiLp.zero_apply, sub_zero, abs_le] at h1 ⊢
    constructor <;> nlinarith
  have hcov : ∀ y ∈ A, ∃ v ∈ F, y ∈ lcube s v := fun y hy => by
    have hyv : y ∈ lcube s (fun i => ⌊y i / s⌋) := fun i => by
      have h1 := Int.floor_le (y i / s)
      have h2 := (Int.lt_floor_add_one (y i / s)).le
      rw [le_div_iff₀ hs] at h1
      rw [div_le_iff₀ hs] at h2
      constructor <;> linarith
    refine ⟨_, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, y, hyv, hy⟩, hyv⟩
    have h1 := hAR hy i
    rw [PiLp.zero_apply, sub_zero, abs_le] at h1
    have h2 : (R + 1) / s ≤ m := Nat.le_ceil _
    rw [div_le_iff₀ hs] at h2
    have h3 := hyv i
    rw [Finset.mem_Icc]
    constructor
    · have : (-(m : ℝ)) ≤ ⌊y i / s⌋ := by
        by_contra hlt
        push Not at hlt
        have h4 : ((⌊y i / s⌋ : ℤ) : ℝ) + 1 ≤ -(m : ℝ) := by exact_mod_cast (by exact_mod_cast hlt : ⌊y i / s⌋ < -(m : ℤ))
        nlinarith [mul_le_mul_of_nonneg_left h4 hs.le]
      exact_mod_cast this
    · have : ((⌊y i / s⌋ : ℤ) : ℝ) ≤ m := by
        by_contra hlt
        push Not at hlt
        nlinarith [mul_lt_mul_of_pos_left hlt hs]
      exact_mod_cast this
  have hAT : A ⊆ ⋃ v ∈ F, lcube s v := fun y hy => mem_iUnion₂.2 (by obtain ⟨v, h1, h2⟩ := hcov y hy; exact ⟨v, h1, h2⟩)
  have hT : IsPreconnected (⋃ v ∈ F, lcube s v) := by
    have e : (⋃ v ∈ F, lcube s v) = ⋃ v : F, (A ∪ lcube s v.1) := by
      refine Subset.antisymm (iUnion₂_subset fun v hv => ?_) (iUnion_subset fun v => union_subset hAT ?_)
      · exact subset_union_right.trans (subset_iUnion (fun v : F => A ∪ lcube s v.1) ⟨v, hv⟩)
      · exact subset_iUnion₂ (s := fun v (_ : v ∈ F) => lcube s v) v.1 v.2
    rw [e]
    refine isPreconnected_iUnion ⟨x, mem_iInter.2 fun v => Or.inl hx⟩ fun v => ?_
    obtain ⟨c, hc, hcA⟩ := hFA v.1 v.2
    exact IsPreconnected.union c hcA hc hA (convex_lcube s v.1).isPreconnected
  obtain ⟨n, z, hn, hz0, hzn, hzT, hzs⟩ := exists_cube_chain hs.le hT (hAT hx) (hAT hx')
  have hc : ∀ y : Space d, ∃ c : Space d, (y ∈ ⋃ v ∈ F, lcube s v) → c ∈ A ∧ (y ∈ A → c = y) ∧ ∀ i, |y i - c i| ≤ s := fun y => by
    by_cases hyA : y ∈ A
    · exact ⟨y, fun _ => ⟨hyA, fun _ => rfl, fun i => by simpa using hs.le⟩⟩
    · by_cases hy : y ∈ ⋃ v ∈ F, lcube s v
      · obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hy
        obtain ⟨c, hc, hcA⟩ := hFA v hv
        refine ⟨c, fun _ => ⟨hcA, fun h => absurd h hyA, fun i => ?_⟩⟩
        have h1 := hyv i; have h2 := hc i
        rw [abs_le]; constructor <;> nlinarith
      · exact ⟨y, fun h => absurd h hy⟩
  choose c hc using hc
  refine ⟨n, fun a => c (z a), ?_, ?_, ?_, fun a => (hc _ (hzT a)).1, fun a i => ?_⟩
  · have h1 := card_le_of_subset hs hs1 (by linarith : (1 : ℝ) ≤ R + 1) hsubR
    have h2 : (n : ℝ) ≤ F.card + 1 := by exact_mod_cast hn
    have h3 : (1 : ℝ) ≤ (3 * (R + 1) / s) ^ d := one_le_pow₀ ((one_le_div hs).2 (by linarith))
    linarith
  · change c (z 0) = x; rw [hz0]; exact (hc _ (hAT hx)).2.1 hx
  · change c (z n) = x'; rw [hzn]; exact (hc _ (hAT hx')).2.1 hx'
  · have h1 := (hc _ (hzT a)).2.2 i
    have h2 := (hc _ (hzT (a + 1))).2.2 i
    have h3 := hzs a i
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {X : MeshPoints S ξ}
  {D : DepthParam d} {t : ℝ≥0} {ω : Ω} {l : ℕ} {v : ℕ → Space d → Zd d}

/-- The union of the routes from one mesh point to all others, for one outcome. -/
theorem exists_star (hd : 3 ≤ d) (h : Good X D t ω l v) (hlT : l ≤ ⌊t⌋₊) {R : ℝ} (hR : 1 ≤ R) (hcR : D.geo.core ⊆ cbox 0 R) {N : ℕ}
    (hN : ∀ x ∈ D.geo.domPlus, ∀ i, |x i| ≤ N) {b : ℝ} (hb : ∀ z ∈ D.geo.dom, S.H 0 l z ω ≤ b) :
    ∃ (n : ℕ) (Q : Fin n → ℝ → Space d) (p p' : Fin n → Space d), (∀ i, IsPolygonal (Q i) (p i) (p' i) ∧ MapsTo (Q i) (Icc 0 1) D.geo.dom) ∧
      IsConnected (⋃ i, Q i '' Icc 0 1) ∧ (∀ x ∈ D.geo.core, X.pt t l (v l x) ω ∈ ⋃ i, Q i '' Icc 0 1) ∧
      ∑ i, weightedLength ξ (S.sharp t ω) (Q i) ≤ ENNReal.ofReal ((2 * N + 5) ^ d * Real.exp (d * Real.log 2 * l) *
        (2 * (3 * (R + 1) / (2 : ℝ) ^ (-(l : ℝ))) ^ d * (Real.exp (ξ * b) * (D.P₀.eval (l : ℝ) * unit D t l)))) := by
  classical
  have hs := Sha.two_rpow_pos (l : ℝ)
  have hs1 : (2 : ℝ) ^ (-(l : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
  have hP := h.eval_ge l
  have hu := h.unit_pos l
  set c : ℝ := 2 * (3 * (R + 1) / (2 : ℝ) ^ (-(l : ℝ))) ^ d * (Real.exp (ξ * b) * (D.P₀.eval (l : ℝ) * unit D t l)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hjoin : ∀ x ∈ D.geo.core, ∀ x' ∈ D.geo.core,
      Joined ξ (S.sharp t ω) D.geo.dom (X.pt t l (v l x) ω) (X.pt t l (v l x') ω) (ENNReal.ofReal c) := fun x hx x' hx' => by
    obtain ⟨n, z, hn, hz0, hzn, hzA, hzs⟩ := exists_core_chain D.geo.isConnected_core.isPreconnected hR hcR hs hs1 hx hx'
    have h1 := h.chain_level le_rfl hlT hzA (fun a => h.sub_dom (hzA a) le_rfl) (b := b) (fun a q hq => hb q (h.sub_dom (hzA a) le_rfl hq)) hzs n
    rw [hz0, hzn] at h1
    exact h1.mono subset_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hn (by positivity)))
  set F : Finset (Zd d) := (S05Mta.bigBox d N l).filter (· ∈ v l '' D.geo.core) with hF
  have hmem : ∀ x ∈ D.geo.core, v l x ∈ F := fun x hx => by
    refine Finset.mem_filter.2 ⟨S05Mta.mem_bigBox fun i => ?_, x, hx, rfl⟩
    have h1 : vtx l (v l x) ∈ D.geo.dom := h.sub_dom hx le_rfl (edgeDom_sub (D := D) h.poly (h.near l le_rfl hlT x) (vtx_mem_edgeDom l _))
    refine (S05Mta.vtx_bound hd hN h1 i).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨x₀, hx₀⟩ := D.geo.isConnected_core.nonempty
  have hQ : ∀ i : Fin F.card, ∃ Q : ℝ → Space d, IsPolygonal Q (X.pt t l (v l x₀) ω) (X.pt t l (F.equivFin.symm i).1 ω) ∧
      MapsTo Q (Icc 0 1) D.geo.dom ∧ weightedLength ξ (S.sharp t ω) Q ≤ ENNReal.ofReal c := fun i => by
    obtain ⟨x, hx, hxv⟩ := (Finset.mem_filter.1 (F.equivFin.symm i).2).2
    rw [← hxv]
    exact hjoin x₀ hx₀ x hx
  choose Q hQ1 hQ2 hQ3 using hQ
  have h0 : ∀ i, X.pt t l (v l x₀) ω ∈ Q i '' Icc 0 1 := fun i => ⟨0, left_mem_Icc.2 zero_le_one, (IsPolygonal.isPcw (hQ1 i)).source⟩
  have h1 : ∀ x ∈ D.geo.core, X.pt t l (v l x) ω ∈ ⋃ i, Q i '' Icc 0 1 := fun x hx => by
    refine mem_iUnion.2 ⟨F.equivFin ⟨v l x, hmem x hx⟩, 1, right_mem_Icc.2 zero_le_one, ?_⟩
    rw [(IsPolygonal.isPcw (hQ1 _)).target, Equiv.symm_apply_apply]
  refine ⟨F.card, Q, _, _, fun i => ⟨hQ1 i, hQ2 i⟩, ⟨⟨_, h1 x₀ hx₀⟩, isPreconnected_iUnion ⟨_, mem_iInter.2 h0⟩ fun i => ?_⟩, h1, ?_⟩
  · exact isPreconnected_Icc.image _ (IsPolygonal.isPcw (hQ1 i)).continuousOn
  · refine (Finset.sum_le_sum fun i _ => hQ3 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hc0)
    exact (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (S05Mta.card_bigBox d N l)

end NonposCharge.Proofs.S05Cor
