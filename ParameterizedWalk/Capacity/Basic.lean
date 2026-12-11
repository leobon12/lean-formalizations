import ParameterizedWalk.Analysis.GreenIdentity
import BouRabeeGwynne.PaperObjects
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Brownian 1-capacity in a domain `D` (packet PW2-C1)

Definition 1.3(b) of the revised paper (PDF p. 4) uses `Cap`, "Brownian 1-capacity in `D`": the 1-capacity of the
Dirichlet form of Brownian motion killed on leaving `D` ([FOT11] §2.1). With the normalisation of ruling W8 (`B_t = W_{2t}`,
generator `Δ`), this form is `E(u, u) = ∫_D |∇u|² dx` on `H¹₀(D)`, reference measure Lebesgue measure on `D` ([FOT11]
Example 4.4.1 and Theorem 4.4.3: the part of the Brownian form on `D` is the form of the killed process), and
`E₁(u, u) = E(u, u) + ∫_D u² dx`.

**The definition used here.** [FOT11] defines, for open `G ⊆ D`, `Cap(G) = inf {E₁(u,u) : u ∈ H¹₀(D), u ≥ 1 a.e. on G}`,
and for arbitrary `A ⊆ D`, `Cap(A) = inf {Cap(G) : G open, A ⊆ G ⊆ D}` ((2.1.1)–(2.1.2)). Mathlib has no Sobolev spaces,
so we use the equivalent description through smooth test functions:

* `compactCapacity D K = inf {E₁(φ) : φ ∈ C_c^∞(D), φ ≥ 1 on K}` for compact `K` ([FOT11] Lemma 2.2.7: on compact sets the
  capacity is the infimum over a special standard core, and `C_c^∞(D)` is one for the killed Brownian form);
* `openCapacity D G = sup {compactCapacity D K : K ⊆ G compact}` for open `G` (inner regularity of the Choquet capacity on
  open sets, [FOT11] Theorem 2.1.1 (continuity along increasing sequences));
* `brownianCapacity D A = inf {openCapacity D G : G open, A ⊆ G ⊆ D}` (the outer regularisation, as in [FOT11]).

The three steps are consistent: `brownianCapacity_eq_openCapacity` (open sets) and `brownianCapacity_eq_compactCapacity`
(compact sets). A set not contained in `D` gets the value `∞` (it is outside the state space of the killed process).

Basic properties proved here: monotonicity in the set and in the domain, `Cap(∅) = 0`, the Lebesgue lower bound
`λ(A) ≤ Cap(A)` (`volume_le_brownianCapacity`), positivity on nonempty open sets, finiteness on compact subsets of `D`.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### Test functions and the 1-energy -/

/-- The test class `C_c^∞(D)`: smooth, compactly supported, with topological support in `D`. -/
def IsCapTestFunction (D : Set (Euc d)) (φ : Euc d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D

/-- The 1-energy `E₁(φ, φ) = ∫ |∇φ|² dx + ∫ φ² dx` of the killed speed-2 Brownian form (generator `Δ`, ruling W8), as an
extended nonnegative number (finite on test functions: `energyOne_lt_top`). -/
noncomputable def energyOne (φ : Euc d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖gradient φ x‖ ^ 2 + φ x ^ 2)

/-! ### The capacity -/

/-- The capacity of a compact set: `inf {E₁(φ) : φ ∈ C_c^∞(D), φ ≥ 1 on K}` ([FOT11] Lemma 2.2.7). -/
noncomputable def compactCapacity (D K : Set (Euc d)) : ℝ≥0∞ :=
  ⨅ (φ : Euc d → ℝ) (_ : IsCapTestFunction D φ) (_ : ∀ x ∈ K, 1 ≤ φ x), energyOne φ

/-- The capacity of an open set, by inner regularity: `sup {compactCapacity D K : K ⊆ G compact}`. -/
noncomputable def openCapacity (D G : Set (Euc d)) : ℝ≥0∞ :=
  ⨆ (K : Set (Euc d)) (_ : IsCompact K) (_ : K ⊆ G), compactCapacity D K

/-- **Brownian 1-capacity in `D`** (Definition 1.3(b); [FOT11] (2.1.2)): the 1-capacity of Brownian motion (speed 2,
generator `Δ`) killed on leaving `D`, `Cap(A) = inf {Cap(G) : G open, A ⊆ G ⊆ D}`. It is `∞` for `A ⊄ D`. -/
noncomputable def brownianCapacity (D A : Set (Euc d)) : ℝ≥0∞ :=
  ⨅ (G : Set (Euc d)) (_ : IsOpen G) (_ : A ⊆ G) (_ : G ⊆ D), openCapacity D G

/-! ### Test functions -/

namespace IsCapTestFunction

variable {D D' : Set (Euc d)} {φ : Euc d → ℝ}

theorem zero : IsCapTestFunction D (0 : Euc d → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

theorem mono (h : IsCapTestFunction D' φ) (hD : D' ⊆ D) : IsCapTestFunction D φ :=
  ⟨h.1, h.2.1, h.2.2.trans hD⟩

theorem const_mul (h : IsCapTestFunction D φ) (c : ℝ) : IsCapTestFunction D fun x => c * φ x :=
  ⟨contDiff_const.mul h.1, h.2.1.mul_left (f := fun _ => c),
    (tsupport_mul_subset_right (f := fun _ => c)).trans h.2.2⟩

theorem differentiable (h : IsCapTestFunction D φ) : Differentiable ℝ φ :=
  h.1.differentiable (by simp)

theorem continuous_gradient (h : IsCapTestFunction D φ) : Continuous (gradient φ) := by
  have hf : Continuous (fderiv ℝ φ) := h.1.continuous_fderiv (by simp)
  exact (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp hf

theorem hasCompactSupport_gradient (h : IsCapTestFunction D φ) : HasCompactSupport (gradient φ) :=
  h.2.1.mono' fun x hx => by
    by_contra hmem
    exact hx (gradient_eq_zero_of_notMem_tsupport hmem)

/-- The energy integrand of a test function is continuous with compact support. -/
theorem integrable_energy (h : IsCapTestFunction D φ) :
    Integrable fun x => ‖gradient φ x‖ ^ 2 + φ x ^ 2 := by
  refine Continuous.integrable_of_hasCompactSupport
    ((h.continuous_gradient.norm.pow 2).add (h.1.continuous.pow 2)) ?_
  refine h.2.1.mono' fun x hx => ?_
  by_contra hmem
  apply hx
  simp [gradient_eq_zero_of_notMem_tsupport hmem, image_eq_zero_of_notMem_tsupport hmem]

end IsCapTestFunction

/-! ### The energy -/

theorem energyOne_lt_top {D : Set (Euc d)} {φ : Euc d → ℝ} (h : IsCapTestFunction D φ) : energyOne φ < ⊤ := by
  have hint := h.integrable_energy
  unfold energyOne
  have hnn : 0 ≤ᵐ[volume] fun x => ‖gradient φ x‖ ^ 2 + φ x ^ 2 :=
    Eventually.of_forall fun x => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.ofReal_lt_top

@[simp] theorem energyOne_zero : energyOne (0 : Euc d → ℝ) = 0 := by
  have h0 : gradient (0 : Euc d → ℝ) = 0 := by
    funext x
    simp [gradient, fderiv_zero]
  simp [energyOne, h0]

theorem gradient_const_mul {φ : Euc d → ℝ} {x : Euc d} (hφ : DifferentiableAt ℝ φ x) (c : ℝ) :
    gradient (fun y => c * φ y) x = c • gradient φ x := by
  simp only [gradient, fderiv_const_mul hφ c, map_smul]

/-- `E₁(cφ) = c² E₁(φ)`. -/
theorem energyOne_const_mul {φ : Euc d → ℝ} (hφ : Differentiable ℝ φ) (c : ℝ) :
    energyOne (fun x => c * φ x) = ENNReal.ofReal (c ^ 2) * energyOne φ := by
  unfold energyOne
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [gradient_const_mul (hφ x) c, norm_smul, ← ENNReal.ofReal_mul (sq_nonneg c)]
  congr 1
  rw [Real.norm_eq_abs]
  ring_nf
  rw [sq_abs]
  ring

/-- `λ(K) ≤ E₁(φ)` when `φ ≥ 1` on `K`. -/
theorem volume_le_energyOne {K : Set (Euc d)} {φ : Euc d → ℝ} (hK : MeasurableSet K) (hφK : ∀ x ∈ K, 1 ≤ φ x) :
    volume K ≤ energyOne φ := by
  calc volume K = ∫⁻ x, K.indicator 1 x := (lintegral_indicator_one hK).symm
    _ ≤ energyOne φ := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hφK x hx
        nlinarith [sq_nonneg ‖gradient φ x‖]
      · rw [indicator_of_notMem hx]
        exact zero_le

/-! ### Monotonicity -/

section Mono

variable {D D' K K' G G' A A' : Set (Euc d)}

theorem compactCapacity_mono (h : K ⊆ K') : compactCapacity D K ≤ compactCapacity D K' :=
  iInf₂_mono fun _ _ => iInf_mono' fun hφ => ⟨fun x hx => hφ x (h hx), le_rfl⟩

theorem compactCapacity_le {φ : Euc d → ℝ} (hφ : IsCapTestFunction D φ) (hφK : ∀ x ∈ K, 1 ≤ φ x) :
    compactCapacity D K ≤ energyOne φ :=
  (iInf₂_le φ hφ).trans (iInf_le _ hφK)

theorem le_compactCapacity {c : ℝ≥0∞}
    (h : ∀ φ : Euc d → ℝ, IsCapTestFunction D φ → (∀ x ∈ K, 1 ≤ φ x) → c ≤ energyOne φ) :
    c ≤ compactCapacity D K :=
  le_iInf₂ fun ψ hψ => le_iInf fun hψK => h ψ hψ hψK

/-- A smaller domain has fewer test functions. -/
theorem compactCapacity_mono_domain (hD : D' ⊆ D) : compactCapacity D K ≤ compactCapacity D' K :=
  le_compactCapacity fun _ hφ hφK => compactCapacity_le (hφ.mono hD) hφK

theorem compactCapacity_empty : compactCapacity D (∅ : Set (Euc d)) = 0 :=
  le_antisymm ((compactCapacity_le IsCapTestFunction.zero (by simp)).trans_eq energyOne_zero) zero_le

theorem compactCapacity_le_openCapacity (hK : IsCompact K) (hKG : K ⊆ G) :
    compactCapacity D K ≤ openCapacity D G :=
  le_iSup₂_of_le K hK (le_iSup_of_le hKG le_rfl)

theorem openCapacity_le {c : ℝ≥0∞} (h : ∀ K, IsCompact K → K ⊆ G → compactCapacity D K ≤ c) :
    openCapacity D G ≤ c :=
  iSup₂_le fun K hK => iSup_le fun hKG => h K hK hKG

theorem openCapacity_mono (h : G ⊆ G') : openCapacity D G ≤ openCapacity D G' :=
  openCapacity_le fun _ hK hKG => compactCapacity_le_openCapacity hK (hKG.trans h)

theorem openCapacity_mono_domain (hD : D' ⊆ D) : openCapacity D G ≤ openCapacity D' G :=
  openCapacity_le fun _ hK hKG => (compactCapacity_mono_domain hD).trans (compactCapacity_le_openCapacity hK hKG)

theorem brownianCapacity_le_openCapacity (hG : IsOpen G) (hAG : A ⊆ G) (hGD : G ⊆ D) :
    brownianCapacity D A ≤ openCapacity D G :=
  (iInf₂_le G hG).trans ((iInf_le _ hAG).trans (iInf_le _ hGD))

theorem le_brownianCapacity {c : ℝ≥0∞} (h : ∀ G, IsOpen G → A ⊆ G → G ⊆ D → c ≤ openCapacity D G) :
    c ≤ brownianCapacity D A :=
  le_iInf₂ fun G hG => le_iInf fun hAG => le_iInf fun hGD => h G hG hAG hGD

/-- **Monotonicity** of the capacity. -/
theorem brownianCapacity_mono (h : A ⊆ A') : brownianCapacity D A ≤ brownianCapacity D A' :=
  le_brownianCapacity fun _ hG hA'G hGD => brownianCapacity_le_openCapacity hG (h.trans hA'G) hGD

/-- A smaller domain gives a larger capacity. -/
theorem brownianCapacity_mono_domain (hD : D' ⊆ D) : brownianCapacity D A ≤ brownianCapacity D' A :=
  le_brownianCapacity fun _ hG hAG hGD' =>
    (brownianCapacity_le_openCapacity hG hAG (hGD'.trans hD)).trans (openCapacity_mono_domain hD)

/-- Outside the state space the capacity is `∞`. -/
theorem brownianCapacity_eq_top_of_not_subset (h : ¬ A ⊆ D) : brownianCapacity D A = ⊤ :=
  top_le_iff.1 (le_brownianCapacity fun _ _ hAG hGD => absurd (hAG.trans hGD) h)

theorem subset_of_brownianCapacity_ne_top (h : brownianCapacity D A ≠ ⊤) : A ⊆ D := by
  by_contra hA
  exact h (brownianCapacity_eq_top_of_not_subset hA)

/-- On open sets the capacity is the inner-regular `openCapacity`. -/
theorem brownianCapacity_eq_openCapacity (hG : IsOpen G) (hGD : G ⊆ D) :
    brownianCapacity D G = openCapacity D G :=
  le_antisymm (brownianCapacity_le_openCapacity hG subset_rfl hGD)
    (le_brownianCapacity fun _ _ hGG' _ => openCapacity_mono hGG')

/-- The capacity of an open set is the supremum of the capacities of its compact subsets. -/
theorem brownianCapacity_open_eq_iSup (hG : IsOpen G) (hGD : G ⊆ D) :
    brownianCapacity D G = ⨆ (K : Set (Euc d)) (_ : IsCompact K) (_ : K ⊆ G), compactCapacity D K :=
  brownianCapacity_eq_openCapacity hG hGD

@[simp] theorem brownianCapacity_empty : brownianCapacity D (∅ : Set (Euc d)) = 0 := by
  refine le_antisymm ((brownianCapacity_le_openCapacity isOpen_empty subset_rfl (empty_subset D)).trans ?_)
    zero_le
  refine openCapacity_le fun K _ hK => ?_
  rw [subset_empty_iff.1 hK, compactCapacity_empty]

/-- For an open `G ⊆ D`, there are open supersets of `A` whose capacities approach `Cap(A)` (outer regularity). -/
theorem exists_isOpen_lt_of_lt {c : ℝ≥0∞} (h : brownianCapacity D A < c) :
    ∃ G, IsOpen G ∧ A ⊆ G ∧ G ⊆ D ∧ brownianCapacity D G < c := by
  unfold brownianCapacity at h
  simp only [iInf_lt_iff] at h
  obtain ⟨G, hG, hAG, hGD, hlt⟩ := h
  exact ⟨G, hG, hAG, hGD, (brownianCapacity_eq_openCapacity hG hGD).trans_lt hlt⟩

end Mono

/-! ### Compact sets -/

section Compact

variable {D K : Set (Euc d)}

/-- On compact sets the capacity is `compactCapacity` (consistency of the three-step definition). -/
theorem brownianCapacity_eq_compactCapacity (hK : IsCompact K) (hKD : K ⊆ D) (hD : IsOpen D) :
    brownianCapacity D K = compactCapacity D K := by
  refine le_antisymm ?_ (le_brownianCapacity fun G _ hKG _ => compactCapacity_le_openCapacity hK hKG)
  refine le_compactCapacity fun φ hφ hφK => ?_
  -- For `0 < η < 1`, the open set `{φ > 1 - η} ∩ D` contains `K`, and `φ / (1 - η)` is admissible for its compacts.
  have key : ∀ n : ℕ, brownianCapacity D K ≤ ENNReal.ofReal ((1 + 1 / ((n : ℝ) + 1)) ^ 2) * energyOne φ := by
    intro n
    set η : ℝ := 1 / ((n : ℝ) + 2) with hη
    have hη0 : 0 < η := by positivity
    have hη1 : η < 1 := by
      rw [hη, div_lt_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    set G : Set (Euc d) := D ∩ {x | 1 - η < φ x} with hG
    have hGo : IsOpen G := hD.inter (isOpen_lt continuous_const hφ.1.continuous)
    have hKG : K ⊆ G := fun x hx => ⟨hKD hx, show 1 - η < φ x by linarith [hφK x hx]⟩
    have hc : (1 - η)⁻¹ = 1 + 1 / ((n : ℝ) + 1) := by
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [hη, one_sub_div h2.ne', inv_div, show (n : ℝ) + 2 - 1 = (n : ℝ) + 1 by ring]
      field_simp
      ring
    refine (brownianCapacity_le_openCapacity hGo hKG inter_subset_left).trans ?_
    refine openCapacity_le fun K' _ hK'G => ?_
    refine (compactCapacity_le (hφ.const_mul (1 - η)⁻¹) fun x hx => ?_).trans_eq ?_
    · have hx' : 1 - η < φ x := (hK'G hx).2
      rw [← div_eq_inv_mul, le_div_iff₀ (by linarith)]
      linarith
    · rw [energyOne_const_mul hφ.differentiable, hc]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 + 1 / ((n : ℝ) + 1)) ^ 2) * energyOne φ) atTop
      (𝓝 (energyOne φ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow 2)
    have h2 := ENNReal.Tendsto.mul_const (b := energyOne φ) (ENNReal.tendsto_ofReal h1) (Or.inr (energyOne_lt_top hφ).ne)
    simpa using h2
  exact ge_of_tendsto' hlim key

/-- Compact subsets of `D` have finite capacity. -/
theorem brownianCapacity_lt_top (hK : IsCompact K) (hKD : K ⊆ D) (hD : IsOpen D) : brownianCapacity D K < ⊤ := by
  obtain ⟨χ, V, hχ, hχc, hχD, -, hKV, hχ1⟩ := exists_cutoff_eq_one hK hD hKD
  rw [brownianCapacity_eq_compactCapacity hK hKD hD]
  refine (compactCapacity_le ⟨hχ, hχc, hχD⟩ fun x hx => ?_).trans_lt (energyOne_lt_top ⟨hχ, hχc, hχD⟩)
  rw [hχ1 (hKV hx), Pi.one_apply]

end Compact

/-! ### The Lebesgue lower bound -/

section Lebesgue

variable {D A G : Set (Euc d)}

theorem volume_le_compactCapacity {K : Set (Euc d)} (hK : IsCompact K) : volume K ≤ compactCapacity D K :=
  le_compactCapacity fun _ _ hφK => volume_le_energyOne hK.measurableSet hφK

theorem volume_le_openCapacity (hG : IsOpen G) : volume G ≤ openCapacity D G := by
  rw [hG.measure_eq_iSup_isCompact]
  exact iSup₂_le fun K hKG => iSup_le fun hK =>
    (volume_le_compactCapacity hK).trans (compactCapacity_le_openCapacity hK hKG)

/-- **Lebesgue lower bound**: `λ(A) ≤ Cap(A)` (outer measure on the left). In particular sets of zero capacity are
Lebesgue-null. -/
theorem volume_le_brownianCapacity : volume A ≤ brownianCapacity D A :=
  le_brownianCapacity fun _ hG hAG _ => (measure_mono hAG).trans (volume_le_openCapacity hG)

theorem volume_eq_zero_of_brownianCapacity_eq_zero (h : brownianCapacity D A = 0) : volume A = 0 :=
  le_antisymm (volume_le_brownianCapacity.trans h.le) zero_le

/-- Nonempty open subsets of `D` have positive capacity. -/
theorem brownianCapacity_pos_of_isOpen (hG : IsOpen G) (hne : G.Nonempty) : 0 < brownianCapacity D G :=
  (hG.measure_pos volume hne).trans_le volume_le_brownianCapacity

end Lebesgue

end ParameterizedWalk
