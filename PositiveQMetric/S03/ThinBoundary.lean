import HigherDimLQGMetric.DGZ.Sec41Lemma41
import HigherDimLFPP.Perc.ExtBoundary

/-!
# Thin exterior lattice boundaries

The unnumbered boundary assertion in the proof of Lemma 3.2:
both nearest-neighbor exterior boundaries of a finite connected set are star-connected.
We use the existing unbounded-component definition and the mod-2 discrete Poincaré lemma.
The parity proof works directly with the original set: complementary holes cannot touch the
exterior, so the full boundary cochain is the coboundary of the exterior indicator.
-/

set_option autoImplicit false

open Set Relation
open HigherDimLFPP.Perc
open HigherDimLQGMetric.DGZ

namespace PositiveQMetric

variable {d : ℕ}

/-- The thin inner boundary, with contacts only to the unbounded complement. -/
def innerExtBoundary (S : Set (Zd d)) : Set (Zd d) :=
  {u | u ∈ S ∧ ∃ v ∈ infCluster Sᶜ, LAdj u v}

/-- The thin outer boundary, with nearest-neighbor contacts to the original set. -/
def outerExtBoundary (S : Set (Zd d)) : Set (Zd d) :=
  {v | v ∈ infCluster Sᶜ ∧ ∃ u ∈ S, LAdj u v}

private lemma bdryEdge_const_on_shore {A B : Set (Zd d)}
    (hAB : ∀ a ∈ A, a ∉ B) {Γ : Set (Zd d)} (_hΓA : Γ ⊆ A)
    {a b : Zd d} (ha : a ∈ A) (hb : b ∈ A) : bdryEdge Γ B a b = 0 := by
  exact bdryEdge_eq_zero (hAB a ha) (hAB b hb)

private lemma bdryEdge_eq_of_boundary_mem {A B Γ : Set (Zd d)}
    (hΓA : Γ ⊆ A) {a b : Zd d}
    (ha : a ∈ A → b ∈ B → a ∈ Γ) (hb : b ∈ A → a ∈ B → b ∈ Γ) :
    bdryEdge Γ B a b = bdryEdge A B a b := by
  classical
  unfold bdryEdge
  congr 1
  apply propext
  constructor
  · rintro (⟨haΓ, hbB⟩ | ⟨haB, hbΓ⟩)
    · exact Or.inl ⟨hΓA haΓ, hbB⟩
    · exact Or.inr ⟨haB, hΓA hbΓ⟩
  · rintro (⟨haA, hbB⟩ | ⟨haB, hbA⟩)
    · exact Or.inl ⟨ha haA hbB, hbB⟩
    · exact Or.inr ⟨haB, hb hbA haB⟩

/-- A parity-cut lemma: when the full two-shore cut is closed on squares and both shores
are connected, the vertices on either chosen shore incident to the cut are star-connected. -/
private theorem boundary_connected_of_square_parity {A B : Set (Zd d)}
    (hAB : ∀ a ∈ A, a ∉ B) (hAc : ConnIn A LAdj) (hBc : ConnIn B LAdj)
    (hpar : ∀ x i j,
      bdryEdge A B x (x + Pi.single i 1) +
      bdryEdge A B (x + Pi.single i 1) (x + Pi.single i 1 + Pi.single j 1) +
      bdryEdge A B (x + Pi.single j 1) (x + Pi.single j 1 + Pi.single i 1) +
      bdryEdge A B x (x + Pi.single j 1) = 0) :
    ConnIn {a | a ∈ A ∧ ∃ b ∈ B, LAdj a b} SAdj := by
  classical
  set D : Set (Zd d) := {a | a ∈ A ∧ ∃ b ∈ B, LAdj a b}
  intro a₁ ha₁ a₂ ha₂
  set Γ : Set (Zd d) := {a | ReflTransGen (StepIn D SAdj) a₁ a}
  have hΓD : Γ ⊆ D := fun _ h => mem_of_reflTransGen_stepIn h ha₁
  have hΓA : Γ ⊆ A := fun _ h => (hΓD h).1
  have hΓclose : ∀ a ∈ Γ, ∀ b ∈ D, WithinInf 1 a b → b ∈ Γ := by
    intro a ha b hb hab
    by_cases heq : a = b
    · simpa only [← heq] using ha
    · exact ha.tail ⟨hΓD ha, hb, sAdj_of_withinInf heq hab⟩
  set ω : Zd d → Fin d → ZMod 2 := fun x i => bdryEdge Γ B x (x + Pi.single i 1)
  have hω : ∀ x i j,
      ω x i + ω (x + Pi.single i 1) j + ω (x + Pi.single j 1) i + ω x j = 0 := by
    intro x i j
    simp only [ω]
    by_cases hij : i = j
    · subst hij
      generalize bdryEdge Γ B x (x + Pi.single i 1) = p
      generalize bdryEdge Γ B (x + Pi.single i 1) (x + Pi.single i 1 + Pi.single i 1) = q
      revert p q; decide
    · have c₀ := inCell_self x
      have c₁ := inCell_add_single x i
      have c₂ := inCell_add_single_add_single x hij
      have c₃ := inCell_add_single x j
      rw [show x + Pi.single j 1 + Pi.single i 1 = x + Pi.single i 1 + Pi.single j 1
        from add_right_comm _ _ _]
      by_cases hcell : ∃ a ∈ Γ, InCell x a
      · obtain ⟨a, ha, ca⟩ := hcell
        have hedge : ∀ u v, InCell x u → InCell x v → LAdj u v →
            bdryEdge Γ B u v = bdryEdge A B u v := by
          intro u v cu cv huv
          apply bdryEdge_eq_of_boundary_mem hΓA
          · intro hu hv
            exact hΓclose a ha u ⟨hu, v, hv, huv⟩ (ca.withinInf cu)
          · intro hv hu
            exact hΓclose a ha v ⟨hv, u, hu, huv.symm⟩ (ca.withinInf cv)
        have l₃₂ : LAdj (x + Pi.single j 1) (x + Pi.single i 1 + Pi.single j 1) := by
          have h := lAdj_add_single (x + Pi.single j 1) i
          rwa [add_right_comm] at h
        rw [hedge _ _ c₀ c₁ (lAdj_add_single x i),
          hedge _ _ c₁ c₂ (lAdj_add_single _ j), hedge _ _ c₃ c₂ l₃₂,
          hedge _ _ c₀ c₃ (lAdj_add_single x j)]
        simpa only [add_right_comm] using hpar x i j
      · have hn : ∀ a, InCell x a → a ∉ Γ := by
          intro a ca ha
          exact hcell ⟨a, ha, ca⟩
        rw [bdryEdge_of_notMem (hn _ c₀) (hn _ c₁),
          bdryEdge_of_notMem (hn _ c₁) (hn _ c₂),
          bdryEdge_of_notMem (hn _ c₃) (hn _ c₂),
          bdryEdge_of_notMem (hn _ c₀) (hn _ c₃)]
        decide
  obtain ⟨φ, hφ⟩ := poincareMod2 d ω hω
  have hedge : ∀ a b, LAdj a b → φ b = φ a + bdryEdge Γ B a b := by
    intro a b hab
    obtain ⟨i, hi | hi⟩ := hab.exists_eq_add_single
    · subst hi
      have h := hφ a i
      change φ (a + Pi.single i 1) - φ a = bdryEdge Γ B a (a + Pi.single i 1) at h
      rw [← h]
      ring
    · subst hi
      have h := hφ b i
      change φ (b + Pi.single i 1) - φ b = bdryEdge Γ B b (b + Pi.single i 1) at h
      rw [bdryEdge_comm, ← h]
      generalize φ b = p
      generalize φ (b + Pi.single i 1) = q
      revert p q; decide
  have hφA : ∀ a ∈ A, ∀ a' ∈ A, φ a = φ a' := by
    intro a ha a' ha'
    have hp := hAc a ha a' ha'
    induction hp with
    | refl => rfl
    | @tail b c _ hbc ih =>
      rw [hedge b c hbc.2.2,
        bdryEdge_const_on_shore hAB hΓA hbc.1 hbc.2.1, add_zero]
      exact ih hbc.1
  have hφB : ∀ b ∈ B, ∀ b' ∈ B, φ b = φ b' := by
    intro b hb b' hb'
    have hp := hBc b hb b' hb'
    induction hp with
    | refl => rfl
    | @tail c e _ hce ih =>
      have hnΓ : ∀ z ∈ B, z ∉ Γ := fun z hz hΓ => hAB z (hΓA hΓ) hz
      rw [hedge c e hce.2.2, bdryEdge_of_notMem (hnΓ c hce.1) (hnΓ e hce.2.1),
        add_zero]
      exact ih hce.1
  show a₂ ∈ Γ
  by_contra ha₂Γ
  obtain ⟨b₁, hb₁, hab₁⟩ := ha₁.2
  obtain ⟨b₂, hb₂, hab₂⟩ := ha₂.2
  have e₁ : φ b₁ = φ a₁ + 1 := by
    rw [hedge a₁ b₁ hab₁, bdryEdge_eq_one (show a₁ ∈ Γ from ReflTransGen.refl) hb₁]
  have e₂ : φ b₂ = φ a₂ := by
    rw [hedge a₂ b₂ hab₂, bdryEdge_of_notMem ha₂Γ
      (show b₂ ∉ Γ from fun h => hAB b₂ (hΓA h) hb₂), add_zero]
  have e₃ := hφA a₁ ha₁.1 a₂ ha₂.1
  have e₄ := hφB b₁ hb₁ b₂ hb₂
  rw [e₁, e₂, ← e₃] at e₄
  generalize φ a₁ = p at e₄
  revert p; decide

/-- Lemma 3.2: the thin inner and outer exterior
boundaries of a finite, nonempty nearest-neighbor connected set are star-connected. -/
theorem thin_exterior_boundaries_connected (hd : 3 ≤ d) {S : Set (Zd d)}
    (hSf : S.Finite) (_hSn : S.Nonempty) (hSc : ConnIn S LAdj) :
    ConnIn (innerExtBoundary S) SAdj ∧ ConnIn (outerExtBoundary S) SAdj := by
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hSf
  have hR' : ∀ y, y ∉ Sᶜ → WithinInf R y 0 := fun y hy => hR y (not_not.mp hy)
  have hEc : ConnIn (infCluster Sᶜ) LAdj :=
    (isOpenCluster_infCluster (by omega) hR').2.2.1
  have hES : ∀ v ∈ infCluster Sᶜ, v ∉ S := fun _ hv => hv.1
  have hSE : ∀ u ∈ S, u ∉ infCluster Sᶜ := fun _ hu hv => hv.1 hu
  have hfull : ∀ a b, LAdj a b →
      bdryEdge S (infCluster Sᶜ) a b = indZ2 (infCluster Sᶜ) a + indZ2 (infCluster Sᶜ) b := by
    intro a b hab
    apply bdryEdge_eq_ind hES
    · intro ha
      by_cases hb : b ∈ S
      · exact Or.inl hb
      · exact Or.inr (mem_infCluster_of_lAdj ha hb hab)
    · intro hb
      by_cases ha : a ∈ S
      · exact Or.inl ha
      · exact Or.inr (mem_infCluster_of_lAdj hb ha hab.symm)
  have hpar : ∀ x i j,
      bdryEdge S (infCluster Sᶜ) x (x + Pi.single i 1) +
      bdryEdge S (infCluster Sᶜ) (x + Pi.single i 1) (x + Pi.single i 1 + Pi.single j 1) +
      bdryEdge S (infCluster Sᶜ) (x + Pi.single j 1) (x + Pi.single j 1 + Pi.single i 1) +
      bdryEdge S (infCluster Sᶜ) x (x + Pi.single j 1) = 0 := by
    intro x i j
    rw [hfull _ _ (lAdj_add_single x i), hfull _ _ (lAdj_add_single _ j),
      hfull _ _ (lAdj_add_single _ i), hfull _ _ (lAdj_add_single x j)]
    rw [show x + Pi.single j 1 + Pi.single i 1 = x + Pi.single i 1 + Pi.single j 1
      from add_right_comm _ _ _]
    generalize indZ2 (infCluster Sᶜ) x = p
    generalize indZ2 (infCluster Sᶜ) (x + Pi.single i 1) = q
    generalize indZ2 (infCluster Sᶜ) (x + Pi.single j 1) = r
    generalize indZ2 (infCluster Sᶜ) (x + Pi.single i 1 + Pi.single j 1) = s
    revert p q r s; decide
  constructor
  · exact boundary_connected_of_square_parity hSE hSc hEc hpar
  · have hswap : ∀ a b, bdryEdge (infCluster Sᶜ) S a b = bdryEdge S (infCluster Sᶜ) a b := by
      intro a b
      unfold bdryEdge
      congr 1
      apply propext
      tauto
    have hc := boundary_connected_of_square_parity hES hEc hSc (by
      simpa only [hswap] using hpar)
    have hset : {a | a ∈ infCluster Sᶜ ∧ ∃ b ∈ S, LAdj a b} = outerExtBoundary S := by
      ext a
      simp only [outerExtBoundary, mem_ofPred_eq, lAdj_comm]
    rwa [hset] at hc

/-- An upper coordinate extreme has an outward ray in the unbounded complement.
This assertion does not require finiteness or connectedness of the set. -/
theorem mem_innerExtBoundary_of_coordinate_max {S : Set (Zd d)} {u : Zd d}
    (hu : u ∈ S) (i : Fin d) (hmax : ∀ w ∈ S, w i ≤ u i) :
    u ∈ innerExtBoundary S := by
  let v := u + Pi.single i 1
  have hn : ∀ n : ℕ, v + Pi.single i (n : ℤ) ∉ S := by
    intro n hn
    have hm := hmax _ hn
    simp only [v, add_single_apply_self] at hm
    omega
  have hv : v ∈ infCluster Sᶜ := by
    refine ⟨?_, fun R => ?_⟩
    · simpa only [Nat.cast_zero, Pi.single_zero, add_zero, mem_compl_iff] using hn 0
    · let n : ℕ := (R - v i).toNat + 1
      refine ⟨v + Pi.single i (n : ℤ), ?_,
        reflTransGen_add_single_nat v i n (fun k _ => hn k)⟩
      intro hw
      have hi := hw i
      rw [Pi.zero_apply, sub_zero, add_single_apply_self, abs_le] at hi
      have ht := Int.self_le_toNat (R - v i)
      dsimp only [n] at hi
      omega
  exact ⟨hu, v, hv, lAdj_add_single u i⟩

/-- A lower coordinate extreme has an outward ray in the unbounded complement. -/
theorem mem_innerExtBoundary_of_coordinate_min {S : Set (Zd d)} {u : Zd d}
    (hu : u ∈ S) (i : Fin d) (hmin : ∀ w ∈ S, u i ≤ w i) :
    u ∈ innerExtBoundary S := by
  let v := u + Pi.single i (-1)
  have hn : ∀ n : ℕ, v + Pi.single i (-(n : ℤ)) ∉ S := by
    intro n hn
    have hm := hmin _ hn
    simp only [v, add_single_apply_self] at hm
    omega
  have hv : v ∈ infCluster Sᶜ := by
    refine ⟨?_, fun R => ?_⟩
    · simpa only [Nat.cast_zero, neg_zero, Pi.single_zero, add_zero, mem_compl_iff] using hn 0
    · let n : ℕ := (v i + R).toNat + 1
      refine ⟨v + Pi.single i (-(n : ℤ)), ?_,
        reflTransGen_sub_single_nat v i n (fun k _ => hn k)⟩
      intro hw
      have hi := hw i
      rw [Pi.zero_apply, sub_zero, add_single_apply_self, abs_le] at hi
      have ht := Int.self_le_toNat (v i + R)
      dsimp only [n] at hi
      omega
  have hL : LAdj u v := by
    have h := lAdj_add_single' v i
    have heq : v + Pi.single i 1 = u := by
      simp only [v, add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]
    rwa [heq] at h
  exact ⟨hu, v, hv, hL⟩

/-- Every coordinate maximum of a nonempty finite set is attained on its thin
inner exterior boundary (paper's coordinate-extreme argument in Lemma 3.2). -/
theorem exists_innerExtBoundary_coordinate_max {S : Set (Zd d)}
    (hSf : S.Finite) (hSn : S.Nonempty) (i : Fin d) :
    ∃ u ∈ innerExtBoundary S, ∀ w ∈ S, w i ≤ u i := by
  obtain ⟨u, hu, hm⟩ := S.exists_max_image (fun w => w i) hSf hSn
  exact ⟨u, mem_innerExtBoundary_of_coordinate_max hu i hm, hm⟩

/-- Every coordinate minimum is attained on the thin inner exterior boundary. -/
theorem exists_innerExtBoundary_coordinate_min {S : Set (Zd d)}
    (hSf : S.Finite) (hSn : S.Nonempty) (i : Fin d) :
    ∃ u ∈ innerExtBoundary S, ∀ w ∈ S, u i ≤ w i := by
  obtain ⟨u, hu, hm⟩ := S.exists_min_image (fun w => w i) hSf hSn
  exact ⟨u, mem_innerExtBoundary_of_coordinate_min hu i hm, hm⟩

/-- An integer maximum-norm diameter bound on the inner exterior boundary
controls the whole finite set, without a connectedness assumption. -/
theorem withinInf_of_inner_exterior_boundary {S : Set (Zd d)}
    (hSf : S.Finite) (hSn : S.Nonempty) {L : ℤ}
    (hb : ∀ u ∈ innerExtBoundary S, ∀ v ∈ innerExtBoundary S, WithinInf L u v) :
    ∀ u ∈ S, ∀ v ∈ S, WithinInf L u v := by
  intro u hu v hv i
  obtain ⟨a, ha, hmin⟩ := exists_innerExtBoundary_coordinate_min hSf hSn i
  obtain ⟨b, hbb, hmax⟩ := exists_innerExtBoundary_coordinate_max hSf hSn i
  have hab := hb b hbb a ha i
  rw [abs_le] at hab ⊢
  have hu₁ := hmin u hu
  have hu₂ := hmax u hu
  have hv₁ := hmin v hv
  have hv₂ := hmax v hv
  constructor <;> omega

/-- Lemma 3.2: a real maximum-norm diameter bound on the inner exterior
boundary controls the entire finite set. The coordinate formulation is exactly the
maximum-norm bound and avoids introducing a second lattice distance definition. -/
theorem diameter_le_of_inner_exterior_boundary (_hd : 3 ≤ d) {S : Set (Zd d)}
    (hSf : S.Finite) (hSn : S.Nonempty) {L : ℝ} (_hL : 0 ≤ L)
    (hb : ∀ u ∈ innerExtBoundary S, ∀ v ∈ innerExtBoundary S,
      ∀ i, |((u i : ℝ) - (v i : ℝ))| ≤ L) :
    ∀ u ∈ S, ∀ v ∈ S, ∀ i, |((u i : ℝ) - (v i : ℝ))| ≤ L := by
  intro u hu v hv i
  obtain ⟨a, ha, hmin⟩ := exists_innerExtBoundary_coordinate_min hSf hSn i
  obtain ⟨b, hbb, hmax⟩ := exists_innerExtBoundary_coordinate_max hSf hSn i
  have hab := hb b hbb a ha i
  rw [abs_le] at hab ⊢
  have hu₁ : (a i : ℝ) ≤ u i := by exact_mod_cast hmin u hu
  have hu₂ : (u i : ℝ) ≤ b i := by exact_mod_cast hmax u hu
  have hv₁ : (a i : ℝ) ≤ v i := by exact_mod_cast hmin v hv
  have hv₂ : (v i : ℝ) ≤ b i := by exact_mod_cast hmax v hv
  constructor <;> linarith

#print axioms thin_exterior_boundaries_connected
#print axioms mem_innerExtBoundary_of_coordinate_max
#print axioms mem_innerExtBoundary_of_coordinate_min
#print axioms exists_innerExtBoundary_coordinate_max
#print axioms exists_innerExtBoundary_coordinate_min
#print axioms withinInf_of_inner_exterior_boundary
#print axioms diameter_le_of_inner_exterior_boundary

end PositiveQMetric
