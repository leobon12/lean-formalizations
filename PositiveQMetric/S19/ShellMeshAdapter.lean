import PositiveQMetric.S19.ShellMesh
import PositiveQMetric.S19.B_Inputs
import PositiveQMetric.S13.Cubical

/-!
# SV-19.13 → the backward worker's geometric inputs

PR-SV-19-B proves SV-19.14–SV-19.16 (`B_14`–`B_16`) from two abstract inputs
naming SV-19.13: `S19.SV19_13ShellGeometryInput` (patch covering, anchors,
buffers, reference points, connected anchor graph, edge boxes) and
`S19.SV19_13MeshQuantitiesInput` (vertex/edge count `≤ K 2^{(d−1)j}` and
local scales comparable to `2^{−j}`). This module **proves both** for the
concrete hollow-shell mesh of `ShellMesh.lean`, in normalized coordinates:

* shells `S_j = {r_j < |x|_∞ < r_{j+1}}`;
* arms are the continuous paths between the two shell boundaries, in either
  direction;
* anchors are the grid points `η_j n` with `|n|_∞ = K_j`;
* patch arms cross the annulus `η_j ≤ |x−u|_∞ ≤ 2η_j`;
* buffers are the closed boxes `|x−u|_∞ ≤ 4η_j`;
* the opposite reference point is `u + 3η_j e₁`;
* the anchor graph has king moves; the edge boxes are the union of the two
  `2η_j` boxes.

It only imports B's input definitions; no B file is edited.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

section Family

variable {d : ℕ} (r : ℕ → ℝ) {a R : ℝ} (n₀ : ℕ) (hr0 : 0 < r 0) (hmono : Monotone r)
  (hR : ∀ j, r j ≤ R) (hgap : ∀ j, a * (1 / 2 : ℝ) ^ j ≤ r (j + 1) - r j)
  (hn₀ : 16 * (1 / 2 : ℝ) ^ n₀ ≤ a)

include hr0 hmono in
theorem s19_family_r_pos (j : ℕ) : 0 < r j := lt_of_lt_of_le hr0 (hmono (Nat.zero_le j))

include hgap hn₀ in
theorem s19_family_gap (j : ℕ) :
    16 * (((1 / 2 : ℚ) ^ (j + n₀) : ℚ) : ℝ) ≤ r (j + 1) - r j := by
  have hη : (((1 / 2 : ℚ) ^ (j + n₀) : ℚ) : ℝ) = (1 / 2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ j := by
    push_cast; rw [pow_add]; ring
  rw [hη]
  calc 16 * ((1 / 2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ j) = (16 * (1 / 2 : ℝ) ^ n₀) * (1 / 2 : ℝ) ^ j := by
        ring
    _ ≤ a * (1 / 2 : ℝ) ^ j := by gcongr
    _ ≤ r (j + 1) - r j := hgap j

/-- The mesh of the `j`th shell of the family. -/
def s19FamilyMesh (j : ℕ) : S19ShellMeshData :=
  s19ShellMesh r n₀ j (s19_family_r_pos r hr0 hmono j) (s19_family_gap r n₀ hgap hn₀ j)

end Family

section Geometry

variable {d : ℕ} (M : ℕ → S19ShellMeshData)

/-- Open shells. -/
def s19FamS (j : ℕ) : Set (Space d) := {x | (M j).r₁ < linfDist 0 x ∧ linfDist 0 x < (M j).r₂}

/-- Crossing arms of the closed `j`th shell, in either direction. -/
def s19FamArm (j : ℕ) (A : ℝ → Space d) (s t : ℝ) : Prop :=
  s ≤ t ∧ ContinuousOn A (Icc s t) ∧
    ((linfDist 0 (A s) ≤ (M j).r₁ ∧ (M j).r₂ ≤ linfDist 0 (A t)) ∨
      ((M j).r₂ ≤ linfDist 0 (A s) ∧ linfDist 0 (A t) ≤ (M j).r₁))

/-- Anchor indices. -/
def s19FamV (j : ℕ) : Finset (Fin d → ℤ) := s19Layer d (M j).K

/-- Anchors. -/
def s19FamU (j : ℕ) (n : Fin d → ℤ) : Space d := (M j).anchor n

/-- Opposite reference points `u + 3η e₁`. -/
def s19FamU' (j : ℕ) (n : Fin d → ℤ) : Space d :=
  (M j).anchor n + (3 * ((M j).η : ℝ)) • HigherDimLFPP.e₁ d

/-- Patch buffers. -/
def s19FamBuf (j : ℕ) (n : Fin d → ℤ) : Set (Space d) :=
  {x | linfDist ((M j).anchor n) x ≤ 4 * (M j).η}

/-- Patch-annulus crossings, in either direction. -/
def s19FamPatchArm (j : ℕ) (n : Fin d → ℤ) (A : ℝ → Space d) (s t : ℝ) : Prop :=
  s ≤ t ∧
    ((linfDist ((M j).anchor n) (A s) = (M j).η ∧
        linfDist ((M j).anchor n) (A t) = 2 * (M j).η) ∨
      (linfDist ((M j).anchor n) (A s) = 2 * (M j).η ∧
        linfDist ((M j).anchor n) (A t) = (M j).η)) ∧
    ∀ u ∈ Icc s t, ((M j).η : ℝ) ≤ linfDist ((M j).anchor n) (A u) ∧
      linfDist ((M j).anchor n) (A u) ≤ 2 * (M j).η

/-- The king-move anchor graph. -/
def s19FamG (j : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj n n' := n ≠ n' ∧ n ∈ s19FamV M j ∧ n' ∈ s19FamV M j ∧ ∀ i, |n i - n' i| ≤ 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, fun i => by rw [abs_sub_comm]; exact h.2.2.2 i⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Edge set. -/
def s19FamEd (j : ℕ) : Finset (Sym2 (Fin d → ℤ)) := by
  classical
  exact ((s19FamV M j ×ˢ s19FamV M j).filter (fun q => (s19FamG M j).Adj q.1 q.2)).image
    (fun q => s(q.1, q.2))

/-- Edge boxes: the union of the two `2η` boxes. -/
def s19FamBox (j : ℕ) (e : Sym2 (Fin d → ℤ)) : Set (Space d) :=
  {x | ∃ n ∈ e, linfDist ((M j).anchor n) x ≤ 2 * (M j).η}

theorem s19_isCompact_linfBall (c : Space d) (ρ : ℝ) :
    IsCompact {x : Space d | linfDist c x ≤ ρ} := by
  have h := S13.isCompact_linfDist_sublevel (0 : Space d) ρ
  have himg : {x : Space d | linfDist c x ≤ ρ} = (fun y => y + c) '' {x | linfDist 0 x ≤ ρ} := by
    ext x
    constructor
    · intro hx
      refine ⟨x - c, ?_, by simp⟩
      show linfDist 0 (x - c) ≤ ρ
      simpa [HigherDimLQGMetric.DGZ.linfDist] using hx
    · rintro ⟨y, hy, rfl⟩
      show linfDist c (y + c) ≤ ρ
      simpa [HigherDimLQGMetric.DGZ.linfDist] using hy
  rw [himg]
  exact h.image (continuous_id.add continuous_const)

/-- **SV-19.13 discharges `SV19_13ShellGeometryInput`.** -/
theorem s19_shellGeometryInput (hd : 2 ≤ d) :
    S19.SV19_13ShellGeometryInput (s19FamS (d := d) M) (s19FamArm (d := d) M)
      (s19FamV (d := d) M) (s19FamU (d := d) M) (s19FamU' (d := d) M)
      (s19FamBuf (d := d) M) (s19FamPatchArm (d := d) M) (s19FamG (d := d) M)
      (s19FamEd (d := d) M) (s19FamBox (d := d) M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- arms have distinct endpoints
    rintro j A s t ⟨-, -, h | h⟩ heq
    · rw [heq] at h; have := (M j).gap; have := (M j).η_pos; linarith [h.1, h.2]
    · rw [heq] at h; have := (M j).gap; have := (M j).η_pos; linarith [h.1, h.2]
  · -- buffers in the shell, compact
    intro j n hn
    refine ⟨fun x hx => (M j).s19_mesh_clearance hn hx, s19_isCompact_linfBall _ _⟩
  · -- patch covering
    rintro j A s t ⟨hst, hA, h | h⟩
    · obtain ⟨n, hn, t₁, t₂, h1, h2, h3, h4, h5, h6⟩ := (M j).s19_patch_covering hst hA h.1 h.2
      exact ⟨n, hn, t₁, t₂, h1, h2, h3, h2, Or.inl ⟨h4, h5⟩, h6⟩
    · obtain ⟨n, hn, t₁, t₂, h1, h2, h3, h4, h5, h6⟩ :=
        (M j).s19_patch_covering_rev hst hA h.1 h.2
      exact ⟨n, hn, t₁, t₂, h1, h2, h3, h2, Or.inr ⟨h4, h5⟩, h6⟩
  · -- the opposite reference point
    intro j n _ γ c₀ c₁ hc hγ h0 h1 _
    have hη := (M j).η_pos
    have hf : ContinuousOn (fun t => linfDist ((M j).anchor n) (γ t)) (Icc c₀ c₁) :=
      (HigherDimLQGMetric.DGZ.continuous_linfDist _).comp_continuousOn hγ
    have hf0 : linfDist ((M j).anchor n) (γ c₀) ≤ (M j).η := by
      rw [h0]; unfold s19FamU; rw [HigherDimLQGMetric.DGZ.linfDist_self]; exact hη.le
    have hf1 : 2 * ((M j).η : ℝ) ≤ linfDist ((M j).anchor n) (γ c₁) := by
      rw [h1]; unfold s19FamU'
      have hd0 : 0 < d := by omega
      have : linfDist ((M j).anchor n)
          ((M j).anchor n + (3 * ((M j).η : ℝ)) • HigherDimLFPP.e₁ d) = 3 * (M j).η := by
        rw [s19_linfDist_eq, add_sub_cancel_left]
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro i
          rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by positivity)]
          have : |(WithLp.ofLp (HigherDimLFPP.e₁ d) : Fin d → ℝ) i| ≤ 1 := by
            rw [HigherDimLFPP.e₁_ofLp]; split_ifs <;> simp
          nlinarith
        · have := norm_le_pi_norm
            (WithLp.ofLp ((3 * ((M j).η : ℝ)) • HigherDimLFPP.e₁ d) : Fin d → ℝ) ⟨0, hd0⟩
          rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
            HigherDimLFPP.e₁_ofLp] at this
          simpa [abs_of_pos (show (0 : ℝ) < 3 * (M j).η by positivity)] using this
      rw [this]; linarith
    obtain ⟨t₁, t₂, h1', h2', h3', h4', h5', h6'⟩ :=
      s19_exists_crossing_subinterval hc hf (by linarith) hf0 hf1
    exact ⟨t₁, t₂, h1', h2', h3', h2', Or.inl ⟨h4', h5'⟩, h6'⟩
  · -- adjacency gives edges
    intro j v w hvw
    simp only [s19FamEd, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    exact ⟨(v, w), ⟨⟨hvw.2.1, hvw.2.2.1⟩, hvw⟩, rfl⟩
  · -- connectivity
    intro j v hv w hw
    have hrt := s19_layer_connected hd hv hw
    induction hrt with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      by_cases hbc' : b = c
      · subst hbc'; exact ih hbc.1
      · exact (ih hbc.1).trans (SimpleGraph.Adj.reachable ⟨hbc', hbc.1, hbc.2.1, hbc.2.2⟩)
  · -- edge boxes in the shell, containing both anchors
    intro j v w hvw
    refine ⟨?_, ⟨v, Sym2.mem_mk_left v w, ?_⟩, ⟨w, Sym2.mem_mk_right v w, ?_⟩⟩
    · rintro x ⟨n, hn, hx⟩
      have hnV : n ∈ s19FamV M j := by
        rcases Sym2.mem_iff.mp hn with rfl | rfl
        · exact hvw.2.1
        · exact hvw.2.2.1
      have hη := (M j).η_pos
      exact (M j).s19_mesh_clearance hnV (hx.trans (by linarith))
    · unfold s19FamU; rw [HigherDimLQGMetric.DGZ.linfDist_self]; have := (M j).η_pos; linarith
    · unfold s19FamU; rw [HigherDimLQGMetric.DGZ.linfDist_self]; have := (M j).η_pos; linarith
  · -- edge boxes compact
    intro j e _
    induction e using Sym2.ind with
    | h v w =>
      have : s19FamBox M j s(v, w) =
          {x | linfDist ((M j).anchor v) x ≤ 2 * (M j).η} ∪
            {x | linfDist ((M j).anchor w) x ≤ 2 * (M j).η} := by
        ext x
        simp only [s19FamBox, Sym2.mem_iff, mem_setOf_eq, mem_union]
        constructor
        · rintro ⟨n, rfl | rfl, hx⟩
          · exact Or.inl hx
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact ⟨v, Or.inl rfl, hx⟩
          · exact ⟨w, Or.inr rfl, hx⟩
      rw [this]
      exact (s19_isCompact_linfBall _ _).union (s19_isCompact_linfBall _ _)

/-- Edge count: at most `3^d` per anchor. -/
theorem s19_famEd_card_le (j : ℕ) :
    (s19FamEd (d := d) M j).card ≤ 3 ^ d * (s19FamV (d := d) M j).card := by
  classical
  set V := s19FamV (d := d) M j
  have hsub : ∀ e ∈ s19FamEd (d := d) M j, e ∈ V.biUnion (fun v =>
      (V.filter (fun w => ∀ i, |v i - w i| ≤ 1)).image (fun w => s(v, w))) := by
    intro e he
    unfold s19FamEd at he
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product] at he
    obtain ⟨⟨v, w⟩, ⟨⟨hv, hw⟩, hadj⟩, rfl⟩ := he
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨v, hv, w, ⟨hw, hadj.2.2.2⟩, rfl⟩
  calc (s19FamEd (d := d) M j).card
      ≤ (V.biUnion (fun v =>
          (V.filter (fun w => ∀ i, |v i - w i| ≤ 1)).image (fun w => s(v, w)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ V, ((V.filter (fun w => ∀ i, |v i - w i| ≤ 1)).image (fun w => s(v, w))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ v ∈ V, (V.filter (fun w => ∀ i, |v i - w i| ≤ 1)).card :=
        Finset.sum_le_sum fun v _ => Finset.card_image_le
    _ ≤ ∑ _v ∈ V, 3 ^ d := by
        apply Finset.sum_le_sum
        intro v _
        exact s19_neighbours_card_le (M j).K v
    _ = 3 ^ d * V.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end Geometry

section FamilyQuantities

variable {d : ℕ} (r : ℕ → ℝ) {a R : ℝ} (n₀ : ℕ) (hr0 : 0 < r 0) (hmono : Monotone r)
  (hR : ∀ j, r j ≤ R) (hgap : ∀ j, a * (1 / 2 : ℝ) ^ j ≤ r (j + 1) - r j)
  (hn₀ : 16 * (1 / 2 : ℝ) ^ n₀ ≤ a)

theorem s19_familyMesh_eta (j : ℕ) :
    ((s19FamilyMesh r n₀ hr0 hmono hgap hn₀ j).η : ℝ) = (1 / 2 : ℝ) ^ n₀ * (2 : ℝ) ^ (-(j : ℝ)) := by
  show (((1 / 2 : ℚ) ^ (j + n₀) : ℚ) : ℝ) = _
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  push_cast
  rw [pow_add, one_div, inv_pow, inv_pow]
  ring

include hR in
theorem s19_familyMesh_card (j : ℕ) :
    ((s19Layer d (s19FamilyMesh r n₀ hr0 hmono hgap hn₀ j).K).card : ℝ) ≤
      2 * d * (2 * R * 2 ^ n₀ + 1) ^ (d - 1) * (2 : ℝ) ^ ((d - 1) * j) := by
  set M := s19FamilyMesh r n₀ hr0 hmono hgap hn₀ j
  have hcard := M.card_le (d := d) (hR (j + 1))
  have hηM : (M.η : ℝ) = (1 / 2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ j := by
    show (((1 / 2 : ℚ) ^ (j + n₀) : ℚ) : ℝ) = _
    push_cast; rw [pow_add]; ring
  have hR0 : 0 ≤ R := le_trans hr0.le (hR 0)
  have hbase : 2 * R / (M.η : ℝ) + 1 ≤ (2 * R * 2 ^ n₀ + 1) * 2 ^ j := by
    rw [hηM]
    have e : 2 * R / ((1 / 2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ j) = 2 * R * 2 ^ n₀ * 2 ^ j := by
      rw [show (1 / 2 : ℝ) ^ n₀ = ((2 : ℝ) ^ n₀)⁻¹ by rw [one_div, inv_pow],
        show (1 / 2 : ℝ) ^ j = ((2 : ℝ) ^ j)⁻¹ by rw [one_div, inv_pow]]
      field_simp
    rw [e]
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  calc ((s19Layer d M.K).card : ℝ) ≤ 2 * d * (2 * R / M.η + 1) ^ (d - 1) := hcard
    _ ≤ 2 * d * ((2 * R * 2 ^ n₀ + 1) * 2 ^ j) ^ (d - 1) := by
        gcongr
        have := M.η_pos
        positivity
    _ = 2 * d * (2 * R * 2 ^ n₀ + 1) ^ (d - 1) * (2 : ℝ) ^ ((d - 1) * j) := by
        rw [mul_pow, ← pow_mul, mul_comm j (d - 1)]; ring

/-- Local scales: `η_j` for patches and `2η_j` for edge boxes. -/
def s19FamDelta (j : ℕ) : (Fin d → ℤ) ⊕ Sym2 (Fin d → ℤ) → ℝ
  | .inl _ => ((s19FamilyMesh r n₀ hr0 hmono hgap hn₀ j).η : ℝ)
  | .inr _ => 2 * ((s19FamilyMesh r n₀ hr0 hmono hgap hn₀ j).η : ℝ)

include hR in
/-- **SV-19.13 discharges `SV19_13MeshQuantitiesInput`** for vertices and edges
together, as consumed by `B_16`. -/
theorem s19_meshQuantitiesInput :
    S19.SV19_13MeshQuantitiesInput
      (fun j => (s19FamV (d := d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j).disjSum
        (s19FamEd (d := d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j))
      (s19FamDelta (d := d) r n₀ hr0 hmono hgap hn₀) d
      ((1 / 2 : ℝ) ^ n₀) (2 * (1 / 2 : ℝ) ^ n₀)
      ((1 + 3 ^ d) * (2 * d * (2 * R * 2 ^ n₀ + 1) ^ (d - 1))) := by
  have hR0 : 0 ≤ R := le_trans hr0.le (hR 0)
  refine ⟨by positivity, by positivity, by positivity, fun j => ⟨?_, ?_⟩⟩
  · set M := s19FamilyMesh r n₀ hr0 hmono hgap hn₀
    rw [Finset.card_disjSum]
    have hE := s19_famEd_card_le (d := d) M j
    have hV := s19_familyMesh_card (d := d) r n₀ hr0 hmono hR hgap hn₀ j
    have hcast : (((s19FamV (d := d) M j).card + (s19FamEd (d := d) M j).card : ℕ) : ℝ) ≤
        (1 + 3 ^ d) * ((s19FamV (d := d) M j).card : ℝ) := by
      have : ((s19FamEd (d := d) M j).card : ℝ) ≤ 3 ^ d * ((s19FamV (d := d) M j).card : ℝ) := by
        exact_mod_cast hE
      push_cast; linarith
    calc (((s19FamV (d := d) M j).card + (s19FamEd (d := d) M j).card : ℕ) : ℝ)
        ≤ (1 + 3 ^ d) * ((s19FamV (d := d) M j).card : ℝ) := hcast
      _ ≤ (1 + 3 ^ d) * (2 * d * (2 * R * 2 ^ n₀ + 1) ^ (d - 1) * (2 : ℝ) ^ ((d - 1) * j)) := by
          gcongr; exact hV
      _ = _ := by ring
  · intro i _
    have hη := s19_familyMesh_eta r n₀ hr0 hmono hgap hn₀ j
    have hpos : 0 < (1 / 2 : ℝ) ^ n₀ * (2 : ℝ) ^ (-(j : ℝ)) := by positivity
    rcases i with v | e
    · simp only [s19FamDelta, hη]
      constructor
      · exact le_rfl
      · nlinarith
    · simp only [s19FamDelta, hη]
      constructor
      · nlinarith
      · nlinarith

end FamilyQuantities

end PositiveQMetric

#print axioms PositiveQMetric.s19_shellGeometryInput
#print axioms PositiveQMetric.s19_famEd_card_le
#print axioms PositiveQMetric.s19_familyMesh_card
#print axioms PositiveQMetric.s19_meshQuantitiesInput
