import MinkowskiContent.Frozen.CoverNum
import MinkowskiContent.Endgame.Defs
import HigherDimLQGMetric.Metric.Internal
import HigherDimLQGMetric.Sharp.ScaledMetric

/-!
# Internal covering numbers and free cores (blueprint A, `## Draft statements`; packet MA-2)

Source: `source/minkowski-content-2026-11-24.pdf` ([MC]) §2 (covering numbers), §4.1 (Lemma 4.1), §13 (free cores);
blueprint `blueprint/A.md` §A2.2, §A4.1 and its `## Draft statements`.

* `internalCoverNum D U ε C = N_ε(C; D^U)` (the paper's internal counts: closed balls of the internal metric `D^U` of
  radius `ε`, **centres in `U`**) is packet MA-5's `MinkowskiContent.Endgame.internalCoverNum` (verbatim the blueprint draft;
  MA-5's note: "import it rather than redefining"); it is opened here;
* `freeCore D ε C = {x ∈ C : D(x, ∂C) > ε}` and `freeCoreNum D ε C = N_ε(freeCore; D)` (ambient closed balls, centres
  anywhere, the frozen `coverNum`);
* `coverCount U T ρ ε`: the common abstract count (centres in `U`, targets `T`, a `[0, ∞]`-valued "distance" `ρ`), with
  `coverNum` and `internalCoverNum` as instances (`coverNum_eq_coverCount`, `internalCoverNum_eq_coverCount`), the finite
  characterization `coverCount_le_iff` and the transport under bijections `coverCount_image_equiv`;
* `internalCoverNum_affine` (`N_ε(C; (D(r·+z))^U) = N_ε(z + rC; D^{z+rU})`) and `internalCoverNum_smul`
  (`N_ε(C; (λD)^U) = N_{ε/λ}(C; D^U)`);
* `isOpen_freeCore`: the free core is open (for every set `C`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Coarse

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (internalCoverNum)

variable {d : ℕ}

/-! ## Definitions -/

/-- The free core `{x ∈ C : D(x, ∂C) > ε}`. -/
def freeCore (D : ContMetric d) (ε : ℝ) (C : Set (Rd d)) : Set (Rd d) :=
  {x | x ∈ C ∧ ENNReal.ofReal ε < Metric.infEDist (D.pt x) (D.pt '' frontier C)}

/-- `F_ε(C) = N_ε(free core; D)` (ambient closed balls, centres anywhere). -/
def freeCoreNum (D : ContMetric d) (ε : ℝ) (C : Set (Rd d)) : ℕ∞ := coverNum D ε (freeCore D ε C)

/-- The abstract count: the minimal number of centres in `U` such that every point `x` of `T` is within `ρ x c ≤ ε` of one
of them. -/
def coverCount (U T : Set (Rd d)) (ρ : Rd d → Rd d → ℝ≥0∞) (ε : ℝ≥0∞) : ℕ∞ :=
  ⨅ (S : Set (Rd d)) (_ : S ⊆ U) (_ : ∀ x ∈ T, ∃ c ∈ S, ρ x c ≤ ε), S.encard

theorem internalCoverNum_eq_coverCount (D : ContMetric d) (U : Set (Rd d)) (ε : ℝ) (C : Set (Rd d)) :
    internalCoverNum D U ε C = coverCount U C (D.internal U) (ENNReal.ofReal ε) := rfl

/-- The frozen ambient count is the abstract count with centres anywhere and `ρ = D`. -/
theorem coverNum_eq_coverCount (D : ContMetric d) (ε : ℝ) (A : Set (Rd d)) :
    coverNum D ε A = coverCount univ A (fun x c => ENNReal.ofReal (D.1 (x, c))) (ENNReal.ofReal ε) := by
  unfold coverNum Metric.externalCoveringNumber coverCount
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun S _ => le_iInf fun hS => ?_
    refine (iInf₂_le (D.pt '' S) ?_).trans (D.pt_injective.injOn.encard_image).le
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hxc⟩ := hS x hx
    refine ⟨D.pt c, mem_image_of_mem _ hc, ?_⟩
    change edist (D.pt x) (D.pt c) ≤ _
    rw [ContMetric.edist_pt]
    exact hxc
  · refine le_iInf₂ fun C hC => ?_
    refine (iInf₂_le (D.unpt '' C) (subset_univ _)).trans ?_
    refine (iInf_le _ fun x hx => ?_).trans (Function.Injective.injOn (fun a b h => h) |>.encard_image).le
    obtain ⟨c, hc, hxc⟩ := hC ⟨x, hx, rfl⟩
    refine ⟨D.unpt c, mem_image_of_mem _ hc, ?_⟩
    have h1 : edist (D.pt x) (D.pt (D.unpt c)) ≤ ENNReal.ofReal ε := hxc
    rwa [ContMetric.edist_pt] at h1

/-! ## The abstract count -/

theorem coverCount_le_encard {U T : Set (Rd d)} {ρ : Rd d → Rd d → ℝ≥0∞} {ε : ℝ≥0∞} {S : Set (Rd d)}
    (hSU : S ⊆ U) (hS : ∀ x ∈ T, ∃ c ∈ S, ρ x c ≤ ε) : coverCount U T ρ ε ≤ S.encard :=
  iInf₂_le_of_le S hSU (iInf_le _ hS)

theorem coverCount_empty (U : Set (Rd d)) (ρ : Rd d → Rd d → ℝ≥0∞) (ε : ℝ≥0∞) :
    coverCount U ∅ ρ ε = 0 :=
  le_antisymm ((coverCount_le_encard (empty_subset U) fun _ hx => absurd hx (notMem_empty _)).trans_eq
    encard_empty) zero_le

/-- **Finite characterization**: `N ≤ k` iff `T = ∅` or there are `k` centres in `U` (with repetitions) covering `T`. -/
theorem coverCount_le_iff {U T : Set (Rd d)} {ρ : Rd d → Rd d → ℝ≥0∞} {ε : ℝ≥0∞} (k : ℕ) :
    coverCount U T ρ ε ≤ k ↔
      T = ∅ ∨ ∃ c : Fin k → Rd d, (∀ i, c i ∈ U) ∧ ∀ x ∈ T, ∃ i, ρ x (c i) ≤ ε := by
  constructor
  · intro h
    rcases T.eq_empty_or_nonempty with hT | hT
    · exact Or.inl hT
    right
    have hlt : coverCount U T ρ ε < (k : ℕ∞) + 1 :=
      h.trans_lt (ENat.lt_add_one_iff (ENat.natCast_ne_top k) |>.2 le_rfl)
    simp only [coverCount, iInf_lt_iff] at hlt
    obtain ⟨S, hSU, hS, hSk⟩ := hlt
    have hSk' : S.encard ≤ k := (ENat.lt_add_one_iff (ENat.natCast_ne_top k)).1 hSk
    have hSf : S.Finite := finite_of_encard_le_coe hSk'
    obtain ⟨n, f, hfi, hfr⟩ := hSf.fin_param
    have hn : (n : ℕ∞) ≤ k := by
      have := hfi.encard_range
      rw [hfr, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
      rw [← this]; exact hSk'
    have hn' : n ≤ k := by exact_mod_cast hn
    obtain ⟨x₀, hx₀⟩ := hT
    obtain ⟨c₀, hc₀S, -⟩ := hS x₀ hx₀
    rw [← hfr] at hc₀S
    obtain ⟨j₀, -⟩ := hc₀S
    have hnpos : 0 < n := Fin.pos j₀
    refine ⟨fun i => f ⟨(i : ℕ) % n, Nat.mod_lt _ hnpos⟩, fun i => hSU (hfr ▸ mem_range_self _),
      fun x hx => ?_⟩
    obtain ⟨c, hcS, hxc⟩ := hS x hx
    rw [← hfr] at hcS
    obtain ⟨j, rfl⟩ := hcS
    refine ⟨⟨j, j.2.trans_le hn'⟩, ?_⟩
    have hj : ((j : ℕ) % n) = j := Nat.mod_eq_of_lt j.2
    simp only [hj]
    exact hxc
  · rintro (hT | ⟨c, hcU, hc⟩)
    · rw [hT, coverCount_empty]; exact zero_le
    · refine (coverCount_le_encard (S := range c) (by rintro _ ⟨i, rfl⟩; exact hcU i)
        fun x hx => ?_).trans ?_
      · obtain ⟨i, hi⟩ := hc x hx
        exact ⟨c i, mem_range_self i, hi⟩
      · rw [← image_univ]
        refine (encard_image_le c univ).trans ?_
        rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- Transport of the abstract count under a bijection of `ℝ^d`. -/
theorem coverCount_image_equiv (e : Rd d ≃ Rd d) {ρ ρ' : Rd d → Rd d → ℝ≥0∞}
    (hρ : ∀ x c, ρ' (e x) (e c) = ρ x c) (U T : Set (Rd d)) (ε : ℝ≥0∞) :
    coverCount (e '' U) (e '' T) ρ' ε = coverCount U T ρ ε := by
  have key : ∀ (e : Rd d ≃ Rd d) {ρ ρ' : Rd d → Rd d → ℝ≥0∞}, (∀ x c, ρ' (e x) (e c) = ρ x c) →
      ∀ U T : Set (Rd d), coverCount (e '' U) (e '' T) ρ' ε ≤ coverCount U T ρ ε := by
    intro e ρ ρ' hρ U T
    refine le_iInf₂ fun S hSU => le_iInf fun hS => ?_
    refine (coverCount_le_encard (S := e '' S) (image_mono hSU) ?_).trans
      (e.injective.injOn.encard_image).le
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hxc⟩ := hS x hx
    exact ⟨e c, mem_image_of_mem e hc, by rw [hρ]; exact hxc⟩
  refine le_antisymm (key e hρ U T) ?_
  have hρ' : ∀ x c, ρ (e.symm x) (e.symm c) = ρ' x c := fun x c => by
    rw [← hρ, e.apply_symm_apply, e.apply_symm_apply]
  have h := key e.symm hρ' (e '' U) (e '' T)
  rwa [e.symm_image_image, e.symm_image_image] at h

/-- Every `N : ℕ∞` is the infimum of the natural numbers above it. -/
theorem enat_eq_iInf_coe (N : ℕ∞) : N = ⨅ (k : ℕ) (_ : N ≤ k), (k : ℕ∞) := by
  refine le_antisymm (le_iInf₂ fun k hk => hk) ?_
  induction N using ENat.recTopCoe with
  | top => exact le_top
  | coe n => exact iInf₂_le (f := fun (k : ℕ) (_ : (n : ℕ∞) ≤ k) => (k : ℕ∞)) n le_rfl

/-! ## Transport: affine maps and constant multiples -/

/-- **Affine transport**: `N_ε(C; (D(r · + z))^U) = N_ε(rC + z; D^{rU+z})`. -/
theorem internalCoverNum_affine {r : ℝ} (hr : r ≠ 0) (z : Rd d) (D : ContMetric d) (U C : Set (Rd d))
    (ε : ℝ) :
    internalCoverNum (D.affine r hr z) U ε C =
      internalCoverNum D ((fun u => r • u + z) '' U) ε ((fun u => r • u + z) '' C) := by
  let e : Rd d ≃ Rd d :=
    { toFun := fun u => r • u + z
      invFun := fun x => r⁻¹ • (x - z)
      left_inv := fun u => by simp [smul_smul, hr]
      right_inv := fun x => by simp [smul_smul, hr] }
  rw [internalCoverNum_eq_coverCount, internalCoverNum_eq_coverCount]
  have h := coverCount_image_equiv e (ρ := (D.affine r hr z).internal U)
    (ρ' := D.internal ((fun u => r • u + z) '' U))
    (fun x c => (ContMetric.internal_affine hr z D U x c).symm) U C (ENNReal.ofReal ε)
  exact h.symm

/-- **Constant multiples**: `N_ε(C; (λ D)^U) = N_{ε/λ}(C; D^U)` (`λ > 0`). -/
theorem internalCoverNum_smul {c : ℝ} (hc : 0 < c) (D : ContMetric d) (U C : Set (Rd d)) (ε : ℝ) :
    internalCoverNum (D.smul c hc) U ε C = internalCoverNum D U (ε / c) C := by
  unfold internalCoverNum
  refine iInf_congr fun S => iInf_congr fun _ => iInf_congr_Prop ?_ fun _ => rfl
  have key : ∀ a : ℝ≥0∞, ENNReal.ofReal c * a ≤ ENNReal.ofReal ε ↔ a ≤ ENNReal.ofReal (ε / c) := by
    intro a
    rw [ENNReal.ofReal_div_of_pos hc, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hc).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  simp only [ContMetric.internal_smul, key]

/-! ## The free core -/

theorem freeCore_subset (D : ContMetric d) (ε : ℝ) (C : Set (Rd d)) : freeCore D ε C ⊆ C :=
  fun _ hx => hx.1

theorem continuous_infEDist_pt (D : ContMetric d) (S : Set D.Space) :
    Continuous fun x : Rd d => Metric.infEDist (D.pt x) S :=
  continuous_infEDist.comp D.continuous_pt

/-- The free core is `int C ∩ {D(·, ∂C) > ε}`. -/
theorem freeCore_eq (D : ContMetric d) (ε : ℝ) (C : Set (Rd d)) :
    freeCore D ε C = interior C ∩ {x | ENNReal.ofReal ε < Metric.infEDist (D.pt x) (D.pt '' frontier C)} := by
  ext x
  constructor
  · rintro ⟨hxC, hx⟩
    refine ⟨?_, hx⟩
    rw [← self_sdiff_frontier]
    refine ⟨hxC, fun hxf => ?_⟩
    have h0 : Metric.infEDist (D.pt x) (D.pt '' frontier C) = 0 :=
      Metric.infEDist_zero_of_mem ⟨x, hxf, rfl⟩
    rw [h0] at hx
    exact (not_lt_zero hx).elim
  · rintro ⟨hxi, hx⟩
    exact ⟨interior_subset hxi, hx⟩

/-- **The free core is open** (for every set `C`). -/
theorem isOpen_freeCore (D : ContMetric d) (ε : ℝ) (C : Set (Rd d)) : IsOpen (freeCore D ε C) := by
  rw [freeCore_eq]
  exact isOpen_interior.inter (isOpen_lt continuous_const (continuous_infEDist_pt D _))

end MinkowskiContent.Coarse
