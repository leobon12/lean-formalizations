import ReflectedWalk.Harmonic

/-!
# The conclusions of Proposition 1.3, bundled

`EnergyMinSpec G` packages exactly the conclusions of Gwynne–Sung Proposition 1.3 as the
fields of a structure.  Results downstream of Proposition 1.3 — Lemma 2.2, Lemma 2.3,
Definition 1.5, Lemma 2.4 — are proved as theorems taking an `EnergyMinSpec G` as a
hypothesis, so they can be developed independently of, and concurrently with, the
construction of the energy minimizer itself.

This is **not** an axiomatization: nothing here is asserted.  A theorem of the form
`∀ S : EnergyMinSpec G, P S` is vacuous until an `EnergyMinSpec G` is produced, and
producing one is exactly proving Proposition 1.3.  `Proposition13.lean` supplies the
instance, after which every such theorem specializes to the real `energyMin`.

Field names and binder shapes mirror Contract A of `INTERFACES.md` verbatim.
-/

namespace ReflectedWalk

namespace ConductanceGraph

variable {V : Type*} (G : ConductanceGraph V)

/-- The conclusions of Proposition 1.3 for the graph `G`, as data plus properties.
`h A φ` is the energy-minimizing extension of `φ|_A`. -/
structure EnergyMinSpec where
  /-- The energy-minimizing extension operator. -/
  h : Finset V → (V → ℝ) → V → ℝ
  /-- It agrees with the boundary data on `A`. -/
  eqOn : ∀ {A : Finset V}, A.Nonempty → ∀ φ : V → ℝ, Set.EqOn (h A φ) φ ↑A
  /-- It has finite Dirichlet energy. -/
  hasFiniteEnergy : ∀ {A : Finset V}, A.Nonempty → ∀ φ : V → ℝ, G.HasFiniteEnergy (h A φ)
  /-- It minimizes energy among finite-energy competitors agreeing with `φ` on `A`. -/
  le_energy : ∀ {A : Finset V}, A.Nonempty → ∀ φ : V → ℝ, ∀ {f : V → ℝ},
    G.HasFiniteEnergy f → Set.EqOn f φ ↑A → G.Energy (h A φ) ≤ G.Energy f
  /-- It is the *unique* such minimizer. -/
  unique : ∀ {A : Finset V}, A.Nonempty → ∀ φ : V → ℝ, ∀ {f : V → ℝ},
    G.HasFiniteEnergy f → Set.EqOn f φ ↑A →
    (∀ g : V → ℝ, G.HasFiniteEnergy g → Set.EqOn g φ ↑A → G.Energy f ≤ G.Energy g) →
    f = h A φ
  /-- It is discrete harmonic off `A`. -/
  isHarmonicOn : ∀ {A : Finset V}, A.Nonempty → ∀ φ : V → ℝ,
    G.IsHarmonicOn (h A φ) (↑A : Set V)ᶜ
  /-- It depends only on the restriction of `φ` to `A`. -/
  congr' : ∀ {A : Finset V}, A.Nonempty → ∀ {φ ψ : V → ℝ},
    Set.EqOn φ ψ ↑A → h A φ = h A ψ
  /-- Additivity of `φ ↦ h_φ` (Proposition 1.3, linearity). -/
  add : ∀ {A : Finset V}, A.Nonempty → ∀ φ ψ : V → ℝ,
    h A (φ + ψ) = h A φ + h A ψ
  /-- Homogeneity of `φ ↦ h_φ` (Proposition 1.3, linearity). -/
  smul : ∀ {A : Finset V}, A.Nonempty → ∀ (a : ℝ) (φ : V → ℝ),
    h A (a • φ) = a • h A φ
  /-- Constants are their own energy-minimizing extensions. -/
  const : ∀ {A : Finset V}, A.Nonempty → ∀ a : ℝ,
    h A (Function.const V a) = Function.const V a

end ConductanceGraph

end ReflectedWalk
