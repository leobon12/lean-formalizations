import SmallParameterAllDim.R2.Routing.Ports
import SmallParameterAllDim.R2.Gen.Inputs

/-!
# Assembly of the planar leads: `LeadsInput 2` from the two stub chains (packet LEAD-DG, part (g))

`planning/reports/RB-LEAD2.md` §2.7 and §3.3 (g). A lead is the sequence `p, w₁, z 0 = w₂, …, z K = ĝ` (`leadSeq`): the
port, the stub's first corner, and a lattice chain (`IsStubChain`, delivered by packets (e)/(f)). Then:

* `card_le_of_onGrid_box` — an injective sequence of points of `g + ηℤ²` in `resBox m L` has at most `(2L/η + 1)²`
  terms; with `η ≥ r/(2√2)` and `L ≤ 1` this gives `K + 2 ≤ leadN 2 r` (`add_two_le_leadN`);
* `isLead_leadSeq` — the `IsLead` record of one lead through HDLC's `isLead_of_moves`, with the pre-moves sequence
  `q_j = m + (y_j - m)/(1 - λ)` (`resHomInv`), `λ = r/(√2 L)`, so that the moves are exact (`hyfree` with distance `0`);
  `injOn`, `sep`, `inc` from the depth profile of the stub and the rook lemmas (R2), `sep` with the grid separation (R1);
* `exists_leads_two_of_chains : LeadChainsInput → LeadsInput 2` — the two leads, with the cross-lead conditions from
  disjointness and (R1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric
open HigherDimLFPP (Rd)
open HigherDimLQGContinuity.Routing (OnGrid resBox gridRound leadR leadU leadN gpC0 gpC1 IsLead resHom)
open HigherDimLQGContinuity.Topology (ArcModuli)

namespace SmallParameterAllDim.R2.Routing

/-! ### Small facts about axis-parallel segments -/

lemma axisSeg_of_coord_eq {a b : Rd 2} (i : Fin 2) (h : a i = b i) : AxisSeg a b := by
  fin_cases i
  · exact Or.inl h
  · exact Or.inr h

lemma coord_eq_of_mem_segment {a b x : Rd 2} (i : Fin 2) (h : a i = b i) (hx : x ∈ segment ℝ a b) :
    x i = a i := by
  have := coord_bounds_of_mem_segment hx i
  rw [← h, min_self, max_self] at this
  exact le_antisymm this.2 this.1

/-- A rook step that changes coordinate `k` keeps the other coordinate. -/
lemma RookAdj.oc_eq {η : ℝ} {a b : Rd 2} (h : RookAdj η a b) (k : Fin 2) (hk : a k ≠ b k) :
    a (oc k) = b (oc k) := by
  have hcases : (k = 0 ∧ oc k = 1) ∨ (k = 1 ∧ oc k = 0) := by
    fin_cases k <;> simp [oc]
  rcases hcases with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ <;> rw [ho]
  · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 hk
  · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd h1 hk
    · exact h1

/-! ### Counting lattice points in the box -/

/-- An injective sequence `z 0, …, z K` of points of `g + ηℤ²` in `resBox m L` has `K + 1 ≤ (2L/η + 1)²`. -/
theorem card_le_of_onGrid_box {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L) {g m : Rd 2} {K : ℕ} {z : ℕ → Rd 2}
    (hinj : ∀ j ≤ K, ∀ j' ≤ K, z j = z j' → j = j') (hg : ∀ j ≤ K, OnGrid η g (z j))
    (hbox : ∀ j ≤ K, z j ∈ resBox m L) : ((K + 1 : ℕ) : ℝ) ≤ (2 * L / η + 1) ^ 2 := by
  classical
  have hg' : ∀ j, ∃ c : Fin 2 → ℤ, j ≤ K → ∀ i, z j i = g i + η * c i := by
    intro j
    by_cases hj : j ≤ K
    · obtain ⟨c, hc⟩ := hg j hj
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose c hc using hg'
  set lo : Fin 2 → ℤ := fun i => ⌈(m i - L - g i) / η⌉ with hlo
  set B : ℕ := ⌊2 * L / η⌋₊ with hB
  -- bounds on the integer coordinates
  have hbnd : ∀ j ≤ K, ∀ i, lo i ≤ c j i ∧ ((c j i - lo i : ℤ) : ℝ) ≤ 2 * L / η := by
    intro j hj i
    have hzi := hbox j hj i
    rw [abs_le, hc j hj i] at hzi
    have h1 : (m i - L - g i) / η ≤ (c j i : ℝ) := by
      rw [div_le_iff₀ hη]; linarith
    have h2 : (c j i : ℝ) ≤ (m i + L - g i) / η := by
      rw [le_div_iff₀ hη]; linarith
    have h3 : (m i - L - g i) / η ≤ (lo i : ℝ) := Int.le_ceil _
    refine ⟨Int.ceil_le.2 h1, ?_⟩
    push_cast
    have e : (m i + L - g i) / η - (m i - L - g i) / η = 2 * L / η := by field_simp; ring
    linarith
  set φ : ℕ → ℕ × ℕ := fun j => ((c j 0 - lo 0).toNat, (c j 1 - lo 1).toNat) with hφ
  have hmaps : ∀ j ∈ Finset.range (K + 1), φ j ∈ Finset.range (B + 1) ×ˢ Finset.range (B + 1) := by
    intro j hj
    have hjK : j ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hle : ∀ i, (c j i - lo i).toNat ≤ B := by
      intro i
      obtain ⟨h1, h2⟩ := hbnd j hjK i
      apply Nat.le_floor
      have : (((c j i - lo i).toNat : ℕ) : ℝ) = ((c j i - lo i : ℤ) : ℝ) := by
        have := Int.toNat_of_nonneg (show 0 ≤ c j i - lo i by omega)
        exact_mod_cast this
      rw [this]; exact h2
    simp only [Finset.mem_product, Finset.mem_range, hφ]
    exact ⟨Nat.lt_succ_of_le (hle 0), Nat.lt_succ_of_le (hle 1)⟩
  have hinjφ : Set.InjOn φ (Finset.range (K + 1) : Set ℕ) := by
    intro j hj j' hj' he
    simp only [Finset.coe_range, mem_Iio] at hj hj'
    have hjK : j ≤ K := by omega
    have hj'K : j' ≤ K := by omega
    simp only [hφ, Prod.mk.injEq] at he
    apply hinj j hjK j' hj'K
    ext i
    have hci : c j i = c j' i := by
      fin_cases i
      · have h1 := (hbnd j hjK 0).1
        have h2 := (hbnd j' hj'K 0).1
        have := he.1
        simp only [Fin.zero_eta, Fin.isValue] at *
        omega
      · have h1 := (hbnd j hjK 1).1
        have h2 := (hbnd j' hj'K 1).1
        have := he.2
        simp only [Fin.mk_one, Fin.isValue] at *
        omega
    rw [hc j hjK i, hc j' hj'K i, hci]
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinjφ
  rw [Finset.card_range, Finset.card_product, Finset.card_range] at hcard
  have hB' : (B : ℝ) ≤ 2 * L / η := Nat.floor_le (by positivity)
  calc ((K + 1 : ℕ) : ℝ) ≤ (((B + 1) * (B + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ((B : ℝ) + 1) ^ 2 := by push_cast; ring
    _ ≤ (2 * L / η + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- The edge cap: `K + 2 ≤ leadN 2 r` when `K + 1 ≤ (2L/η + 1)²`, `η ≥ r/(2√2)`, `0 < L ≤ 1`. -/
lemma add_two_le_leadN {η L r : ℝ} {K : ℕ} (hr : 0 < r) (hL : 0 < L) (hL1 : L ≤ 1)
    (hηr : r / (2 * √2) ≤ η) (hK : ((K + 1 : ℕ) : ℝ) ≤ (2 * L / η + 1) ^ 2) : K + 2 ≤ leadN 2 r := by
  have hs : (0 : ℝ) < √2 := by positivity
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hηr
  have h1 : 2 * L / η ≤ 4 * √2 / r := by
    rw [div_le_div_iff₀ hη hr]
    have h2 : r ≤ 2 * √2 * η := by rwa [div_le_iff₀ (by positivity), mul_comm] at hηr
    have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have e : 16 * √((2 : ℕ) : ℝ) * 5 / (20 * r) = 4 * √2 / r := by
    push_cast; field_simp; ring
  have h3 : ((K + 1 : ℕ) : ℝ) ≤ (16 * √((2 : ℕ) : ℝ) * 5 / (20 * r) + 2) ^ 2 := by
    rw [e]
    refine hK.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have := Nat.le_floor h3
  unfold HigherDimLQGContinuity.Routing.leadN
  omega

/-! ### The lead sequence -/

/-- The lead `p, w, z 0, z 1, …`. -/
def leadSeq (p w : Rd 2) (z : ℕ → Rd 2) : ℕ → Rd 2
  | 0 => p
  | 1 => w
  | j + 2 => z j

@[simp] lemma leadSeq_zero (p w : Rd 2) (z : ℕ → Rd 2) : leadSeq p w z 0 = p := rfl
@[simp] lemma leadSeq_one (p w : Rd 2) (z : ℕ → Rd 2) : leadSeq p w z 1 = w := rfl
@[simp] lemma leadSeq_add_two (p w : Rd 2) (z : ℕ → Rd 2) (j : ℕ) : leadSeq p w z (j + 2) = z j := rfl

/-- The inverse homothety `z ↦ m + (z - m)/(1 - λ)`. -/
def resHomInv (m : Rd 2) (lam : ℝ) (z : Rd 2) : Rd 2 := m + (1 - lam)⁻¹ • (z - m)

lemma resHom_resHomInv (m : Rd 2) {lam : ℝ} (h : lam ≠ 1) (z : Rd 2) :
    resHom m lam (resHomInv m lam z) = z := by
  have h1 : (1 - lam) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  simp only [resHom, resHomInv, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ h1, one_smul]
  abel

lemma resHomInv_coord (m : Rd 2) (lam : ℝ) (z : Rd 2) (i : Fin 2) :
    resHomInv m lam z i - m i = (1 - lam)⁻¹ * (z i - m i) := by
  simp [resHomInv]

namespace Stub

variable {S : Stub} {m : Rd 2} {L : ℝ} {I : Set ℝ} {γ : ℝ → Rd 2} {K : ℕ} {z : ℕ → Rd 2}

/-- The first chain step leaves `w₂` along `e_k`: `z 1` has the same other coordinate as `w₂`. -/
lemma oc_one_of_chain (hS : S.Valid) (hz : IsStubChain S m L I γ K z) (hK : 1 ≤ K) :
    z 1 (oc S.k) = S.w2 (oc S.k) := by
  have hadj := hz.rook.adj 0 (by omega)
  have hd := hz.depth_ge 1 le_rfl hK
  have hne : z 0 S.k ≠ z 1 S.k := by
    intro he
    have : S.depth (z 1) = S.depth (z 0) := by unfold depth; rw [he]
    rw [this, hz.start, depth_w2] at hd
    linarith [hS.η_pos]
  rw [← hz.start]
  exact (hadj.oc_eq S.k hne).symm

lemma depth_nonneg_chain (hS : S.Valid) (hz : IsStubChain S m L I γ K z) {j : ℕ} (hj : j ≤ K) :
    0 ≤ S.depth (z j) := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · rw [hz.start, depth_w2]
  · exact hS.η_pos.le.trans (hz.depth_ge j h hj)

/-- Edges of the lead: the first two are the connector, the others are chain edges. -/
lemma leadSeq_axisSeg (hz : IsStubChain S m L I γ K z) {j : ℕ} (hj : j < K + 2) :
    AxisSeg (leadSeq S.p S.w1 z j) (leadSeq S.p S.w1 z (j + 1)) := by
  match j, hj with
  | 0, _ => exact axisSeg_of_coord_eq (oc S.k) (by simp [w1_oc])
  | 1, _ =>
    rw [show (1 : ℕ) + 1 = 0 + 2 from rfl, leadSeq_add_two, hz.start]
    exact axisSeg_of_coord_eq S.k (by simp [w2_k])
  | i + 2, h => exact (hz.rook.adj i (by omega)).axisSeg

lemma leadSeq_onGrid (hS : S.Valid) (hz : IsStubChain S m L I γ K z) {ν : ℝ} {o : Rd 2} {M : ℕ}
    (hη : S.η = ν * M) (hgg : OnGrid ν o S.g) (hpg : OnGrid ν o S.p) {j : ℕ} (hj : j ≤ K + 2) :
    OnGrid ν o (leadSeq S.p S.w1 z j) := by
  have hη' : S.η = ν * ((M : ℤ) : ℝ) := by rw [hη, Int.cast_natCast]
  match j, hj with
  | 0, _ => exact hpg
  | 1, _ => exact onGrid_w1_fine hS hη' hgg hpg
  | i + 2, h => exact onGrid_of_coarse (K := M) hgg (hη' ▸ hz.rook.onGrid i (by omega))

/-- Points of the connector have depth `≤ 0`. -/
lemma depth_le_zero_of_mem_connector (hS : S.Valid) {x : Rd 2} (hx : x ∈ S.connector) : S.depth x ≤ 0 :=
  (connector_subset_plug hS hx).2.2

/-- Chain edges after the first have depth `≥ η`. -/
lemma le_depth_of_mem_chain_edge (hz : IsStubChain S m L I γ K z) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < K)
    {x : Rd 2} (hx : x ∈ segment ℝ (z i) (z (i + 1))) : S.η ≤ S.depth x :=
  le_depth_of_mem_segment hx (hz.depth_ge i hi1 hi.le) (hz.depth_ge (i + 1) (by omega) hi)

/-- The first chain edge `[w₂, z 1]` has other coordinate `(w₂)_{k'}`. -/
lemma oc_of_mem_first_edge (hS : S.Valid) (hz : IsStubChain S m L I γ K z) (hK : 1 ≤ K) {x : Rd 2}
    (hx : x ∈ segment ℝ (z 0) (z 1)) : x (oc S.k) = S.w2 (oc S.k) := by
  rw [coord_eq_of_mem_segment (oc S.k) (by rw [oc_one_of_chain hS hz hK, hz.start]) hx, hz.start]

lemma oc_of_mem_seg_p_w1 {x : Rd 2} (hx : x ∈ segment ℝ S.p S.w1) : x (oc S.k) = S.p (oc S.k) :=
  coord_eq_of_mem_segment (oc S.k) (by rw [w1_oc]) hx

lemma k_of_mem_seg_w1_w2 {x : Rd 2} (hx : x ∈ segment ℝ S.w1 S.w2) : x S.k = S.w1 S.k :=
  coord_eq_of_mem_segment S.k (by rw [w2_k]) hx

/-- Non-consecutive edges of a lead are disjoint. -/
lemma leadSeq_disjoint (hS : S.Valid) (hz : IsStubChain S m L I γ K z) {j j' : ℕ} (hjj' : j + 2 ≤ j')
    (hj' : j' < K + 2) :
    Disjoint (segment ℝ (leadSeq S.p S.w1 z j) (leadSeq S.p S.w1 z (j + 1)))
      (segment ℝ (leadSeq S.p S.w1 z j') (leadSeq S.p S.w1 z (j' + 1))) := by
  have hη := hS.η_pos
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨i', rfl⟩ : ∃ i', j' = i' + 2 := ⟨j' - 2, by omega⟩
  simp only [leadSeq_add_two, show i' + 2 + 1 = (i' + 1) + 2 from rfl] at hx'
  match j, hjj', hx with
  | 0, _, hx =>
    simp only [leadSeq_zero] at hx
    rcases Nat.eq_zero_or_pos i' with rfl | hi'
    · -- `[p, w₁]` against `[w₂, z 1]`: other coordinates `p_{k'}` and `(w₂)_{k'} ≥ p_{k'} + η`
      have h1 := oc_of_mem_seg_p_w1 hx
      have h2 := oc_of_mem_first_edge hS hz (by omega) hx'
      have h3 := w2_oc_ge hS
      linarith
    · have h1 := depth_le_zero_of_mem_connector hS (Or.inl hx)
      have h2 := le_depth_of_mem_chain_edge hz hi' (by omega) hx'
      linarith
  | 1, _, hx =>
    simp only [leadSeq_one, show (1 : ℕ) + 1 = 0 + 2 from rfl, leadSeq_add_two, hz.start] at hx
    have hi' : 1 ≤ i' := by omega
    have h1 := depth_le_zero_of_mem_connector hS (Or.inr hx)
    have h2 := le_depth_of_mem_chain_edge hz hi' (by omega) hx'
    linarith
  | i + 2, h, hx =>
    simp only [leadSeq_add_two, show i + 2 + 1 = (i + 1) + 2 from rfl] at hx
    exact Set.disjoint_left.1 (hz.rook.disjoint hη (j := i) (j' := i') (by omega) (by omega)) hx hx'

/-- Distinct vertices. -/
lemma leadSeq_inj (hS : S.Valid) (hr0 : 0 < S.r) (hz : IsStubChain S m L I γ K z) {j j' : ℕ} (hj : j ≤ K + 2)
    (hj' : j' ≤ K + 2) (he : leadSeq S.p S.w1 z j = leadSeq S.p S.w1 z j') : j = j' := by
  have hη := hS.η_pos
  have hr := hS.r_nonneg
  -- depth profile
  have hp : S.depth S.p < 0 := by linarith [depth_p_le hS]
  have hw12 : S.w1 ≠ S.w2 := by
    intro h
    have := w2_oc_ge hS
    rw [← h, w1_oc] at this
    linarith
  have hzd : ∀ i ≤ K, 0 ≤ S.depth (z i) := fun i hi => depth_nonneg_chain hS hz hi
  have hzd1 : ∀ i, 1 ≤ i → i ≤ K → 0 < S.depth (z i) := fun i h1 h2 =>
    lt_of_lt_of_le hη (hz.depth_ge i h1 h2)
  match j, j', hj, hj', he with
  | 0, 0, _, _, _ => rfl
  | 0, 1, _, _, he =>
    exfalso; simp only [leadSeq_zero, leadSeq_one] at he
    have := congrArg S.depth he; rw [depth_w1] at this; linarith
  | 0, i + 2, _, h, he =>
    exfalso; simp only [leadSeq_zero, leadSeq_add_two] at he
    have := congrArg S.depth he; linarith [hzd i (by omega)]
  | 1, 0, _, _, he =>
    exfalso; simp only [leadSeq_zero, leadSeq_one] at he
    have := congrArg S.depth he; rw [depth_w1] at this; linarith
  | 1, 1, _, _, _ => rfl
  | 1, i + 2, _, h, he =>
    exfalso; simp only [leadSeq_one, leadSeq_add_two] at he
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hw12 (he.trans hz.start)
    · have := congrArg S.depth he; rw [depth_w1] at this; linarith [hzd1 i hi (by omega)]
  | i + 2, 0, h, _, he =>
    exfalso; simp only [leadSeq_zero, leadSeq_add_two] at he
    have := congrArg S.depth he; linarith [hzd i (by omega)]
  | i + 2, 1, h, _, he =>
    exfalso; simp only [leadSeq_one, leadSeq_add_two] at he
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hw12 (hz.start.symm.trans he).symm
    · have := congrArg S.depth he; rw [depth_w1] at this; linarith [hzd1 i hi (by omega)]
  | i + 2, i' + 2, h, h', he =>
    simp only [leadSeq_add_two] at he
    have := hz.rook.inj i (by omega) i' (by omega) he
    omega

/-- Consecutive edges meet only in their common vertex. -/
lemma leadSeq_inc (hS : S.Valid) (hz : IsStubChain S m L I γ K z) {j : ℕ} (hj : j + 1 < K + 2) :
    segment ℝ (leadSeq S.p S.w1 z j) (leadSeq S.p S.w1 z (j + 1)) ∩
      segment ℝ (leadSeq S.p S.w1 z (j + 1)) (leadSeq S.p S.w1 z (j + 2)) = {leadSeq S.p S.w1 z (j + 1)} := by
  match j, hj with
  | 0, _ =>
    simp only [leadSeq_zero, zero_add, leadSeq_one, leadSeq_add_two, hz.start]
    apply Subset.antisymm
    · rintro x ⟨hx1, hx2⟩
      exact eq_of_coord S.k (by rw [k_of_mem_seg_w1_w2 hx2])
        (by rw [oc_of_mem_seg_p_w1 hx1, w1_oc])
    · rintro x rfl
      exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  | 1, _ =>
    simp only [leadSeq_one, show (1 : ℕ) + 1 = 0 + 2 from rfl,
      leadSeq_add_two, hz.start]
    apply Subset.antisymm
    · rintro x ⟨hx1, hx2⟩
      have hK : 1 ≤ K := by omega
      rw [← hz.start] at hx2
      exact eq_of_coord S.k (by rw [k_of_mem_seg_w1_w2 hx1, w2_k])
        (oc_of_mem_first_edge hS hz hK hx2)
    · rintro x rfl
      exact ⟨right_mem_segment ℝ _ _, by rw [← hz.start]; exact left_mem_segment ℝ _ _⟩
  | i + 2, h =>
    simp only [leadSeq_add_two, show i + 2 + 1 = (i + 1) + 2 from rfl]
    exact hz.rook.inc hS.η_pos (j := i) (by omega)

/-- Every vertex of the lead lies on an edge. -/
lemma leadSeq_mem_edge {p w : Rd 2} {j : ℕ} (hj : j ≤ K + 2) :
    ∃ e < K + 2, leadSeq p w z j ∈ segment ℝ (leadSeq p w z e) (leadSeq p w z (e + 1)) := by
  rcases Nat.lt_or_ge j (K + 2) with h | h
  · exact ⟨j, h, left_mem_segment ℝ _ _⟩
  · refine ⟨K + 1, by omega, ?_⟩
    rw [show K + 1 + 1 = j by omega]
    exact right_mem_segment ℝ _ _

/-- Edges of the lead are connector edges or chain edges. -/
lemma leadSeq_edge_cases (hz : IsStubChain S m L I γ K z) {j : ℕ} (hj : j < K + 2) :
    segment ℝ (leadSeq S.p S.w1 z j) (leadSeq S.p S.w1 z (j + 1)) ⊆ S.connector ∨
      ∃ i < K, j = i + 2 := by
  match j, hj with
  | 0, _ => exact Or.inl subset_union_left
  | 1, _ =>
    left
    simp only [leadSeq_one, show (1 : ℕ) + 1 = 0 + 2 from rfl, leadSeq_add_two, hz.start]
    exact subset_union_right
  | i + 2, h => exact Or.inr ⟨i, by omega, rfl⟩

/-- The interior vertices have coordinate margin `≥ r/√2`. -/
lemma leadSeq_margin (hP : S.PortHyp m L) (hsmall : 2 * S.r + 2 * S.η ≤ L / 4) (hz : IsStubChain S m L I γ K z)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ K + 2) (i : Fin 2) : |leadSeq S.p S.w1 z j i - m i| + S.r / √2 ≤ L := by
  match j, hj1, hj with
  | 1, _, _ =>
    have h1 := margin_w1 hP hsmall i
    have h2 : S.r / √2 ≤ 2 * S.r := by
      have hr := hP.valid.r_nonneg
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
      nlinarith
    simp only [leadSeq_one]
    linarith
  | i' + 2, _, h => exact hz.margin i' (by omega) i

/-- Clearance `≥ 11 r` of the lead edges from `γ(I)`. -/
lemma leadSeq_clear (hP : S.PortHyp m L) (hrL : S.r ≤ L / 160) (hsmall : 2 * S.r + 2 * S.η ≤ L / 4)
    (hz : IsStubChain S m L I γ K z) (hI : ∀ t ∈ I, γ t ∈ closedBall m (L / 32)) {j : ℕ} (hj : j < K + 2) :
    ∀ x ∈ segment ℝ (leadSeq S.p S.w1 z j) (leadSeq S.p S.w1 z (j + 1)), ∀ t ∈ I, 11 * S.r ≤ dist x (γ t) := by
  intro x hx t ht
  have hr0 := hP.valid.r_nonneg
  rcases leadSeq_edge_cases hz hj with hc | ⟨i, hi, rfl⟩
  · have h1 := inward_connector hP hsmall (hc hx)
    have h2 := le_dist_of_inward hP.valid h1 (hI t ht)
    linarith
  · exact hz.clear i hi x hx t ht

end Stub

open Stub in
/-- **One lead** (RB-LEAD2 §2.7): the lead `p, w₁, z 0, …, z K` of a stub chain is an `IsLead` record (HDLC
`isLead_of_moves` with `q_j = m + (y_j - m)/(1 - λ)`, `λ = r/(√2 L)`). -/
theorem isLead_leadSeq {S : Stub} {m o a : Rd 2} {L ν : ℝ} {I : Set ℝ} {γ : ℝ → Rd 2} {K M : ℕ}
    {z : ℕ → Rd 2} (hP : S.PortHyp m L) (hL : 0 < L) (hL1 : L ≤ 1) (hr : 0 < S.r)
    (hrL : S.r ≤ L / 160) (hν : 0 < ν) (hνr : √((2 : ℕ) : ℝ) * ν ≤ S.r)
    (hη : S.η = ν * M) (hηr : S.r / (2 * √2) ≤ S.η) (hη2 : S.η ≤ 2 * S.r)
    (hpg : OnGrid ν o S.p) (hg : S.g = gridRound ν o a) (ha : ‖a - m‖ ≤ L / 32)
    (hI : ∀ t ∈ I, γ t ∈ closedBall m (L / 32)) (hz : IsStubChain S m L I γ K z) :
    IsLead m L S.p a I γ S.r ν o (leadN 2 S.r) (K + 2) (leadSeq S.p S.w1 z) := by
  have hS := hP.valid
  have hη0 := hS.η_pos
  have hsmall : 2 * S.r + 2 * S.η ≤ L / 4 := by linarith
  set y := leadSeq S.p S.w1 z with hy
  have hs2 : √((2 : ℕ) : ℝ) = √2 := by norm_num
  have hs1 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hs0 : (0 : ℝ) < √2 := by positivity
  have hss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  set lam := S.r / (√((2 : ℕ) : ℝ) * L) with hlam
  have hlamL : lam * L = S.r / √2 := by rw [hlam, hs2]; field_simp
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hlam1 : lam < 1 := by
    rw [hlam, hs2, div_lt_one (by positivity)]
    nlinarith
  have h1lam : 0 < 1 - lam := by linarith
  clear_value lam
  have hgg : OnGrid ν o S.g := hg ▸ HigherDimLQGContinuity.Routing.onGrid_gridRound ν o a
  -- the pre-moves sequence
  set q : ℕ → Rd 2 := fun j => if j = 0 then S.p else if j = K + 2 then a else resHomInv m lam (y j) with hq
  have hq0 : q 0 = S.p := by simp [hq]
  have hqn : q (K + 2) = a := by simp [hq]
  have hqm : ∀ j, 1 ≤ j → j < K + 2 → q j = resHomInv m lam (y j) := by
    intro j h1 h2
    simp only [hq, show j ≠ 0 by omega, show j ≠ K + 2 by omega, ↓reduceIte]
  have hmarg := fun j (h1 : 1 ≤ j) (h2 : j ≤ K + 2) i => leadSeq_margin hP hsmall hz h1 h2 i
  -- coordinates of interior vertices are within `(1 - λ) L`
  have hcoord : ∀ j, 1 ≤ j → j ≤ K + 2 → ∀ i, |y j i - m i| ≤ (1 - lam) * L := by
    intro j h1 h2 i
    have := hmarg j h1 h2 i
    have e : (1 - lam) * L = L - S.r / √2 := by rw [sub_mul, one_mul, hlamL]
    rw [e]; linarith
  have hpbox : S.p ∈ resBox m L := by
    intro i
    rcases eq_or_eq_oc S.k i with rfl | rfl
    · rw [← abs_sign_mul hS.sign, abs_le]
      constructor <;> linarith [hP.inward_p_ge, hP.inward_p_le]
    · linarith [hP.oc_p]
  -- displacement `‖y_j - q_j‖ ≤ r`
  have hdisp : ∀ j ≤ K + 2, ‖y j - q j‖ ≤ S.r := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [hq0]; simp [hy]; exact hr.le
    rcases Nat.lt_or_ge j (K + 2) with h | h
    · rw [hqm j h0 h]
      have e0 : y j - resHomInv m lam (y j) = (1 - (1 - lam)⁻¹) • (y j - m) := by
        simp only [resHomInv]; module
      have e1 : 1 - (1 - lam)⁻¹ = -(lam * (1 - lam)⁻¹) := by
        field_simp; ring
      have e : y j - resHomInv m lam (y j) = (-(lam * (1 - lam)⁻¹)) • (y j - m) := by rw [e0, e1]
      rw [e, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      have hn : ‖y j - m‖ ≤ √((2 : ℕ) : ℝ) * ((1 - lam) * L) :=
        HigherDimLQGContinuity.Routing.norm_le_sqrt_mul_of_abs_le (by positivity)
          (fun i => by simpa using hcoord j h0 h.le i)
      calc lam * (1 - lam)⁻¹ * ‖y j - m‖ ≤ lam * (1 - lam)⁻¹ * (√((2 : ℕ) : ℝ) * ((1 - lam) * L)) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = lam * L * √((2 : ℕ) : ℝ) := by field_simp
        _ = S.r := by rw [hlamL, hs2]; field_simp
    · have hjK : j = K + 2 := le_antisymm hj h
      subst hjK
      rw [hqn]
      have := HigherDimLQGContinuity.Routing.norm_gridRound_sub_le hν o a
      simp only [hy, leadSeq_add_two, hz.stop, hg]
      have hνr' : √2 * ν ≤ S.r := by rwa [hs2] at hνr
      rw [hs2] at this
      nlinarith
  -- the count
  have hbox_z : ∀ j ≤ K, z j ∈ resBox m L := by
    intro j hj i
    have := hz.margin j hj i
    have : 0 ≤ S.r / √2 := by positivity
    linarith
  have hcount := card_le_of_onGrid_box hη0 hL.le (fun j hj j' hj' he => hz.rook.inj j hj j' hj' he)
    hz.rook.onGrid hbox_z
  have hnN := add_two_le_leadN hr hL hL1 hηr hcount
  refine HigherDimLQGContinuity.Routing.isLead_of_moves (d := 2) (by norm_num) hL hr hrL (by linarith) hν hνr
    (by omega) hnN hpbox ha hq0 hqn ?_ ?_ (by simp [hy]) (by simp [hy, hz.stop, hg]) ?_ ?_ ?_ ?_ ?_
  · -- `hqbox`
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [hq0]; exact hpbox
    rcases Nat.lt_or_ge j (K + 2) with h | h
    · rw [hqm j h0 h]
      intro i
      rw [resHomInv_coord, abs_mul, abs_of_pos (inv_pos.2 h1lam), inv_mul_le_iff₀ h1lam]
      exact hcoord j h0 h.le i
    · rw [le_antisymm hj h, hqn]
      intro i
      have := abs_sub_coord_le_dist a m i
      rw [dist_eq_norm] at this
      linarith
  · -- `hqclear`
    intro j hj x hx t ht
    obtain ⟨x', hx', hxx'⟩ := HigherDimLQGContinuity.Routing.exists_mem_segment_near hx
      (hdisp j hj.le) (hdisp (j + 1) hj)
    have h1 := leadSeq_clear hP hrL hsmall hz hI hj x' hx' t ht
    have h2 := dist_triangle x' x (γ t)
    rw [dist_comm x' x, dist_eq_norm x x'] at h2
    linarith
  · -- `hyfree`
    intro j h1 h2
    rw [← hlam, hqm j h1 h2, resHom_resHomInv m hlam1.ne, sub_self, norm_zero]
    positivity
  · -- `hgrid`
    intro j hj
    exact leadSeq_onGrid hS hz hη hgg hpg hj
  · -- `hinj`
    intro j hj j' hj' he
    exact leadSeq_inj hS hr hz hj hj' he
  · -- `hsep`
    intro j j' hjj' hj' x hx x' hx'
    have hν1 : ν ≤ 1 := by
      have : √2 * ν ≤ S.r := by rwa [hs2] at hνr
      nlinarith
    have hR1 := le_dist_of_disjoint_axisSeg hν (leadSeq_onGrid hS hz hη hgg hpg (j := j) (by omega))
      (leadSeq_onGrid hS hz hη hgg hpg (j := j + 1) (by omega))
      (leadSeq_onGrid hS hz hη hgg hpg (j := j') (by omega))
      (leadSeq_onGrid hS hz hη hgg hpg (j := j' + 1) (by omega))
      (leadSeq_axisSeg hz (by omega)) (leadSeq_axisSeg hz hj') (leadSeq_disjoint hS hz hjj' hj') hx hx'
    have : gpC1 4 * ν ^ 3 ≤ ν := by
      unfold HigherDimLQGContinuity.Routing.gpC1
      have : ν ^ 3 ≤ ν := by nlinarith [sq_nonneg ν]
      norm_num
      nlinarith
    linarith
  · -- `hinc`
    intro j hj
    exact leadSeq_inc hS hz hj


open Stub in
/-- **`LeadsInput 2` from the two stub chains** (RB-LEAD2 §2.7, packet (g)): the leads are `leadSeq` of the two stubs and
chains of `LeadChainsInput`; the cross-lead conditions come from disjointness (the connectors lie on opposite port
sides, the rest is the input) and the grid separation (R1). -/
theorem exists_leads_two_of_chains (h : LeadChainsInput) : SmallParameterAllDim.R2.Gen.LeadsInput 2 := by
  intro A α β hA hα hα1 hβ hβ1 m L hL hL1 hbox u hu ν o hν hp₀ hp₁ γ hγ hγm t₀ ht₀ ht₀' hνN hνr
  obtain ⟨M₀, M₁, K₀, K₁, z₀, z₁, hM₀, hM₁, h0l, h0u, h1l, h1u, hc₀, hc₁, hd01, hd0c, hd1c⟩ :=
    h hA hα hα1 hβ hβ1 hL hL1 hbox hu hν hp₀ hp₁ hγ hγm ht₀ ht₀' hνN hνr
  set r := leadR A α β L t₀ with hrdef
  set S₀ := leadStub0 m u o L ν r (ν * M₀) γ with hS₀
  set S₁ := leadStub1 m u o L ν r (ν * M₁) γ with hS₁
  have hr0 : 0 < r := HigherDimLQGContinuity.Routing.leadR_pos hA ht₀ hL
  have hrL : r ≤ L / 160 := HigherDimLQGContinuity.Routing.leadR_le_L hA hα hα1 hβ hβ1 ht₀ hL hL1
  have hη₀ : 0 < ν * M₀ := by positivity
  have hη₁ : 0 < ν * M₁ := by positivity
  have hP₀ : S₀.PortHyp m L := portHyp_leadStub0 hu hL.le hη₀ hr0.le
  have hP₁ : S₁.PortHyp m L := portHyp_leadStub1 hu hL.le hη₁ hr0.le
  have hI₀ : ∀ t ∈ Icc t₀ 1, γ t ∈ closedBall m (L / 32) := fun t ht =>
    hγm t ⟨by linarith [ht.1], ht.2⟩
  have hI₁ : ∀ t ∈ Icc 0 (1 - t₀), γ t ∈ closedBall m (L / 32) := fun t ht =>
    hγm t ⟨ht.1, by linarith [ht.2]⟩
  have ha₀ : ‖γ 0 - m‖ ≤ L / 32 := by rw [← dist_eq_norm]; exact hγm 0 ⟨le_rfl, zero_le_one⟩
  have ha₁ : ‖γ 1 - m‖ ≤ L / 32 := by rw [← dist_eq_norm]; exact hγm 1 ⟨zero_le_one, le_rfl⟩
  have hL₀ : IsLead m L S₀.p (γ 0) (Icc t₀ 1) γ S₀.r ν o (leadN 2 S₀.r) (K₀ + 2) (leadSeq S₀.p S₀.w1 z₀) :=
    isLead_leadSeq hP₀ hL hL1 hr0 hrL hν hνr rfl h0l h0u hp₀ rfl ha₀ hI₀ hc₀
  have hL₁ : IsLead m L S₁.p (γ 1) (Icc 0 (1 - t₀)) γ S₁.r ν o (leadN 2 S₁.r) (K₁ + 2)
      (leadSeq S₁.p S₁.w1 z₁) :=
    isLead_leadSeq hP₁ hL hL1 hr0 hrL hν hνr rfl h1l h1u hp₁ rfl ha₁ hI₁ hc₁
  set y₀ := leadSeq S₀.p S₀.w1 z₀ with hy₀
  set y₁ := leadSeq S₁.p S₁.w1 z₁ with hy₁
  have hsm₀ : 2 * S₀.r + 2 * S₀.η ≤ L / 4 := by
    show 2 * r + 2 * (ν * M₀) ≤ L / 4; linarith
  have hsm₁ : 2 * S₁.r + 2 * S₁.η ≤ L / 4 := by
    show 2 * r + 2 * (ν * M₁) ≤ L / 4; linarith
  -- edges of different leads are disjoint
  have hdisj : ∀ j < K₀ + 2, ∀ j' < K₁ + 2,
      Disjoint (segment ℝ (y₀ j) (y₀ (j + 1))) (segment ℝ (y₁ j') (y₁ (j' + 1))) := by
    intro j hj j' hj'
    rcases leadSeq_edge_cases hc₀ hj with hc | ⟨i, hi, rfl⟩ <;>
      rcases leadSeq_edge_cases hc₁ hj' with hc' | ⟨i', hi', rfl⟩
    · rw [Set.disjoint_left]
      intro x hx hx'
      exact ne_of_inward (η₀ := ν * M₀) (η₁ := ν * M₁) hL (inward_connector hP₀ hsm₀ (hc hx))
        (inward_connector hP₁ hsm₁ (hc' hx')) rfl
    · exact ((hd1c i' hi').symm.mono_left hc)
    · exact (hd0c i hi).mono_right hc'
    · exact hd01 i hi i' hi'
  have hgg₀ : OnGrid ν o S₀.g := HigherDimLQGContinuity.Routing.onGrid_gridRound ν o _
  have hgg₁ : OnGrid ν o S₁.g := HigherDimLQGContinuity.Routing.onGrid_gridRound ν o _
  refine ⟨K₀ + 2, K₁ + 2, y₀, y₁, hL₀, hL₁, ?_, ?_⟩
  · intro j hj j' hj' he
    obtain ⟨e, he_lt, hme⟩ := leadSeq_mem_edge (p := S₀.p) (w := S₀.w1) (z := z₀) hj
    obtain ⟨e', he'_lt, hme'⟩ := leadSeq_mem_edge (p := S₁.p) (w := S₁.w1) (z := z₁) hj'
    rw [← hy₀] at hme
    rw [← hy₁] at hme'
    rw [he] at hme
    exact Set.disjoint_left.1 (hdisj e he_lt e' he'_lt) hme hme'
  · intro j hj j' hj' x hx x' hx'
    have hν1 : ν ≤ 1 := by
      have hs : (1 : ℝ) ≤ √((2 : ℕ) : ℝ) := by rw [Real.one_le_sqrt]; norm_num
      nlinarith
    have hR1 := le_dist_of_disjoint_axisSeg hν
      (leadSeq_onGrid hP₀.valid hc₀ rfl hgg₀ hp₀ (j := j) (by omega))
      (leadSeq_onGrid hP₀.valid hc₀ rfl hgg₀ hp₀ (j := j + 1) (by omega))
      (leadSeq_onGrid hP₁.valid hc₁ rfl hgg₁ hp₁ (j := j') (by omega))
      (leadSeq_onGrid hP₁.valid hc₁ rfl hgg₁ hp₁ (j := j' + 1) (by omega))
      (leadSeq_axisSeg hc₀ hj) (leadSeq_axisSeg hc₁ hj') (hdisj j hj j' hj') hx hx'
    have : gpC1 4 * ν ^ 3 ≤ ν := by
      unfold HigherDimLQGContinuity.Routing.gpC1
      have : ν ^ 3 ≤ ν := by nlinarith [sq_nonneg ν]
      norm_num
      nlinarith
    linarith

end SmallParameterAllDim.R2.Routing
