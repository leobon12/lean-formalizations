import ReflectedWalk.ApproximatingChain
import ReflectedWalk.LaplacianSummable

/-!
# Reversibility of the induced chain

Blueprint Lemma 2.17.A (second paragraph; cf. [GS25, Lemmas 5.6, 5.8]): the induced chain `Ỹⁿ` on a finite
vertex set `S` (Gwynne–Sung (3.4), `ConductanceGraph.inducedTransProb`) is reversible with respect to `π`.
The proof is the one of the blueprint, through the Dirichlet form: the energy minimiser `h_y` with boundary
values `1_y` on `S` is orthogonal to every finite-energy function vanishing on `S`, so
`𝒟(h_x, h_y) = 𝒟(1_x, h_y) = -∑_z c(x,z) h_y(z)` for `x ≠ y` in `S`, and `𝒟` is symmetric.
-/

open Classical

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.ConductanceGraph

variable {V : Type*} (G : ConductanceGraph V) (hG : G.toSimpleGraph.Connected)

/-- `∀ t, 0 ≤ 2ta + t²b` with `b ≥ 0` forces `a = 0`. -/
private lemma eq_zero_of_forall_quadratic_nonneg {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b) : a = 0 := by
  by_contra ha
  have hpos : 0 < b + 1 := by linarith
  have h1 := h (-a / (b + 1))
  have e : 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
    field_simp
    ring
  rw [e] at h1
  have h2 : 0 < a ^ 2 * (b + 2) := mul_pos (by positivity) (by linarith)
  have h3 : -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

/-- First variation: the energy minimiser is orthogonal, for the Dirichlet form, to every finite-energy
function vanishing on `A`. -/
theorem dirichletForm_energyMin_eq_zero {A : Finset V} (hA : A.Nonempty) (φ : V → ℝ) {g : V → ℝ}
    (hg : G.HasFiniteEnergy g) (hgA : ∀ x ∈ A, g x = 0) :
    G.dirichletForm (G.energyMin hG A φ) g = 0 := by
  set h := G.energyMin hG A φ with hh
  have hfin : G.HasFiniteEnergy h := G.energyMin_hasFiniteEnergy hG hA φ
  have hE : ∀ t : ℝ, G.Energy (h + t • g) =
      G.Energy h + 2 * t * G.dirichletForm h g + t ^ 2 * G.Energy g := by
    intro t
    have hg' : G.HasFiniteEnergy (t • g) := hg.smul t
    have hsum : G.HasFiniteEnergy (h + t • g) := hfin.add hg'
    have e1 : G.dirichletForm h (h + t • g) = G.Energy h + t * G.dirichletForm h g := by
      rw [G.dirichletForm_comm, G.dirichletForm_add_left hfin hg' hfin, G.dirichletForm_smul_left,
        G.dirichletForm_self, G.dirichletForm_comm g h]
    have e2 : G.dirichletForm (t • g) (h + t • g) =
        t * (G.dirichletForm h g + t * G.Energy g) := by
      rw [G.dirichletForm_smul_left, G.dirichletForm_comm, G.dirichletForm_add_left hfin hg' hg,
        G.dirichletForm_smul_left, G.dirichletForm_self]
    rw [← G.dirichletForm_self (h + t • g), G.dirichletForm_add_left hfin hg' hsum, e1, e2]
    ring
  refine eq_zero_of_forall_quadratic_nonneg (G.Energy_nonneg g) fun t => ?_
  have hle : G.Energy h ≤ G.Energy (h + t • g) := by
    refine G.energyMin_le_energy hG hA φ (hfin.add (hg.smul t))
      fun x hx => ?_
    have hx' : x ∈ A := hx
    simp only [Pi.add_apply, Pi.smul_apply, hgA x hx', smul_zero, add_zero]
    exact G.energyMin_eqOn hG hA φ hx
  rw [hE t] at hle
  linarith

/-- `𝒟(1_x, f) = -∑_y c(x,y)(f y - f x)` for `f` of finite energy. -/
theorem dirichletForm_indic {f : V → ℝ} (hf : G.HasFiniteEnergy f) (x : V) :
    G.dirichletForm (G.indic x) f = -∑' y, G.lapTerm f x y := by
  have hlap : Summable (G.lapTerm f x) :=
    Summable.of_abs ((G.absSummableAt_iff f x).1 (G.absSummableAt_of_hasFiniteEnergy hf x))
  have hsum : HasSum (fun y => -G.lapTerm f x y) (-∑' y, G.lapTerm f x y) := hlap.hasSum.neg
  have hd₁ : HasSum (fun p : V × V => if p.1 = x then -G.lapTerm f x p.2 else 0)
      (-∑' y, G.lapTerm f x y) := by
    refine ((Prod.mk_right_injective x).hasSum_iff ?_).1 ?_
    · rintro ⟨a, b⟩ hp
      simp only [Set.mem_range, Prod.mk.injEq, not_exists] at hp
      exact ite_eq_right fun hax => hp b ⟨hax.symm, rfl⟩
    · simpa [Function.comp_def] using hsum
  have hd₂ : HasSum (fun p : V × V => if p.2 = x then -G.lapTerm f x p.1 else 0)
      (-∑' y, G.lapTerm f x y) := by
    refine ((Prod.mk_left_injective x).hasSum_iff ?_).1 ?_
    · rintro ⟨a, b⟩ hp
      simp only [Set.mem_range, Prod.mk.injEq, not_exists] at hp
      exact ite_eq_right fun hbx => hp a ⟨rfl, hbx.symm⟩
    · simpa [Function.comp_def] using hsum
  have hpt : ∀ p : V × V, G.gradProd (G.indic x) f p =
      (if p.1 = x then -G.lapTerm f x p.2 else 0) + (if p.2 = x then -G.lapTerm f x p.1 else 0) := by
    rintro ⟨a, b⟩
    simp only [gradProd, lapTerm, indic]
    by_cases ha : a = x <;> by_cases hb : b = x
    · simp [ha, hb, G.c_self]
    · simp [ha, hb]
      ring
    · simp [ha, hb, G.c_symm a x]
      ring
    · simp [ha, hb]
  unfold dirichletForm
  simp_rw [hpt]
  rw [(hd₁.add hd₂).tsum_eq]
  ring

/-- The symmetry behind the reversibility of the induced chain: for `x, y ∈ S`,
`∑_z c(x,z) h_y(z) = ∑_z c(y,z) h_x(z)` with `h_y` the energy minimiser with boundary values `1_y`. -/
theorem tsum_c_mul_energyMin_indic_symm {S : Finset V} (hS : S.Nonempty) {x y : V} (hx : x ∈ S)
    (hy : y ∈ S) :
    ∑' z, G.c x z * G.energyMin hG S (G.indic y) z =
      ∑' z, G.c y z * G.energyMin hG S (G.indic x) z := by
  by_cases hxy : x = y
  · rw [hxy]
  have hind : ∀ a : V, G.HasFiniteEnergy (G.indic a) := fun a =>
    G.hasFiniteEnergy_of_support_subset {a} fun b hb => by
      simpa [indic] using hb
  -- `𝒟(h_a, f) = 𝒟(1_a, f)` for `a ∈ S`, `f = h_b`
  have key : ∀ a b : V, a ∈ S → b ∈ S → a ≠ b →
      G.dirichletForm (G.energyMin hG S (G.indic a)) (G.energyMin hG S (G.indic b)) =
        -∑' z, G.c a z * G.energyMin hG S (G.indic b) z := by
    intro a b ha hb hab
    set hA := G.energyMin hG S (G.indic a) with hhA
    set hB := G.energyMin hG S (G.indic b) with hhB
    have hAf : G.HasFiniteEnergy hA := G.energyMin_hasFiniteEnergy hG hS _
    have hBf : G.HasFiniteEnergy hB := G.energyMin_hasFiniteEnergy hG hS _
    have hgf : G.HasFiniteEnergy (hA - G.indic a) := hAf.sub (hind a)
    have hg0 : ∀ v ∈ S, (hA - G.indic a) v = 0 := fun v hv => by
      simp only [Pi.sub_apply]
      rw [show hA v = G.indic a v from G.energyMin_eqOn hG hS _ hv, sub_self]
    have hdecomp : hA = G.indic a + (hA - G.indic a) := by
      funext v
      simp
    have h0 : G.dirichletForm (hA - G.indic a) hB = 0 := by
      rw [G.dirichletForm_comm]
      exact dirichletForm_energyMin_eq_zero G hG hS _ hgf hg0
    have hBa : hB a = 0 := by
      rw [show hB a = G.indic b a from G.energyMin_eqOn hG hS _ ha]
      simp [indic, hab]
    calc G.dirichletForm hA hB
        = G.dirichletForm (G.indic a + (hA - G.indic a)) hB := by rw [← hdecomp]
      _ = G.dirichletForm (G.indic a) hB + G.dirichletForm (hA - G.indic a) hB :=
          G.dirichletForm_add_left (hind a) hgf hBf
      _ = -∑' z, G.lapTerm hB a z := by rw [h0, add_zero, dirichletForm_indic G hBf a]
      _ = -∑' z, G.c a z * hB z := by
          simp only [lapTerm, hBa, sub_zero]
  have h1 := key x y hx hy hxy
  have h2 := key y x hy hx (Ne.symm hxy)
  rw [G.dirichletForm_comm] at h1
  linarith

/-- **Reversibility of the induced chain** (blueprint Lemma 2.17.A, proof): `π(x) p̃(x,y) = π(y) p̃(y,x)` for
`x, y` in the finite set `S`. -/
theorem pi_mul_inducedTransProb_symm [Nontrivial V] {S : Finset V} (hS : S.Nonempty) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) :
    G.pi x * G.inducedTransProb hG S x y = G.pi y * G.inducedTransProb hG S y x := by
  have key : ∀ a b : V, a ∈ S → b ∈ S →
      G.pi a * G.inducedTransProb hG S a b = ∑' z, G.c a z * G.energyMin hG S (G.indic b) z := by
    intro a b ha hb
    have hpi : G.pi a ≠ 0 := (G.pi_pos_of_connected hG a).ne'
    have hsj : Summable (fun z => G.pi a * G.jumpTerm hG S a b z) :=
      (G.summable_jumpTerm hG hS a b).mul_left _
    have hpt : ∀ z, G.c a z * G.energyMin hG S (G.indic b) z =
        (if z = b then G.c a b else 0) + G.pi a * G.jumpTerm hG S a b z := by
      intro z
      by_cases hz : z ∈ S
      · have hez : G.energyMin hG S (G.indic b) z = G.indic b z :=
          G.energyMin_eqOn hG hS _ hz
        have hj : G.jumpTerm hG S a b z = 0 := by simp [jumpTerm, hz]
        rw [hez, hj, mul_zero, add_zero]
        by_cases hzb : z = b
        · simp [indic, hzb]
        · simp [indic, hzb]
      · have hzb : z ≠ b := fun h => hz (h ▸ hb)
        simp only [jumpTerm, hz, ite_false, hzb, zero_add, harmonicMeasure]
        field_simp
    rw [G.inducedTransProb_of_mem_of_mem hG ha hb, mul_add, mul_div_cancel₀ _ hpi]
    simp_rw [hpt]
    rw [(hasSum_ite_eq b (G.c a b)).summable.tsum_add hsj, tsum_ite_eq, tsum_mul_left]
  rw [key x y hx hy, key y x hy hx]
  exact tsum_c_mul_energyMin_indic_symm G hG hS hx hy

end ParameterizedWalk
