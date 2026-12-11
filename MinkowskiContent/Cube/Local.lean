import MinkowskiContent.Cube.Interfaces
import MinkowskiContent.Profile.Marks

/-!
# Cube assembly (packet MA-6): the marks of §13 satisfy (Z1)–(Z3)

`fineMark … n x = markMap(X'_{t_n,x})` (`X'_{t,x}` = MA-1's `fineShift`) satisfies `IsLocalMarks` with radius
`R = profR d + 2` and law `markLaw D ρ m`:

* (Z1) joint measurability: `markMap` is Borel and `(x, ω) ↦ X'_{t,x}(ω)` is jointly measurable (MA-1);
* (Z3) the law: `X'_{t,x}` has law `fieldXLaw d` (MA-1, (F3));
* (Z2) locality: each coordinate of the mark is a smoothed internal count of `D_{X' + g_n}` on a triple
  `U ⊆ V = B(0, profR d)`; by the locality axiom (II) (applied to the LGF-plus-continuous field `X' + g_n`) and the
  countable characterization of internal counts (MA-2's `coverCond`), it is a.s. a Borel function of `X'|_V`, which is
  measurable for the noise in `B(x, R e^{-t})` at scales `< e^{-t}` (MC-5's `measurable_mark_wnsSigma`); the noise
  σ-algebras are complete.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Cube

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube internalCoverNum)
open MinkowskiContent.Profile (PBall extendP)
open MinkowskiContent.Field (fieldXLaw fineShift)
open MinkowskiContent.Coarse (coverCond exhaust cdense borelCount)

variable {d : ℕ}

/-- Coordinatewise measurability into a product of `[0, ∞]` for an arbitrary σ-algebra. -/
theorem measurable_pi_ennreal_of {α ι : Type*} [mα : MeasurableSpace α] {g : α → ι → ℝ≥0∞}
    (h : ∀ i, Measurable fun x => g x i) : Measurable g :=
  measurable_pi_iff.2 h

/-- The noise σ-algebras are complete. -/
theorem measurable_wnsSigma_of_ae_eq {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] {P : Measure Ω}
    {W : WN d → Ω → ℝ} {S : Set (Rd d)} {b : ℝ} {Zx Zx' : Ω → 𝒵} (hZ : Measurable Zx)
    (hZ' : Measurable[wnsSigma P W S b] Zx') (hZZ' : Zx =ᵐ[P] Zx') : Measurable[wnsSigma P W S b] Zx := by
  intro B hB
  obtain ⟨-, C, hC, hBC⟩ := hZ' hB
  exact ⟨hZ hB, C, hC, (hZZ'.preimage B).trans hBC⟩

/-- `coverCond` only sees `ρ` on pairs `(x, c)` with `x ∈ T₀`, `c ∈ ⋃ K j`. -/
theorem coverCond_congr {K : ℕ → Set (Rd d)} {T₀ : Set (Rd d)} {E : Prop} {A : Rd d → Prop}
    {ρ ρ' : Rd d → Rd d → ℝ≥0∞} (h : ∀ x ∈ T₀, ∀ j, ∀ c ∈ K j, ρ x c = ρ' x c) (ε : ℝ≥0∞) (k : ℕ) :
    coverCond K T₀ E A ρ ε k ↔ coverCond K T₀ E A ρ' ε k := by
  unfold coverCond
  refine or_congr Iff.rfl (exists_congr fun j => forall_congr' fun n => exists_congr fun c => and_congr_right
    fun hc => forall₂_congr fun x hx => imp_congr_right fun _ => exists_congr fun i => ?_)
  rw [h x hx j _ (hc i)]

section Marks

variable {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The open set `V = B(0, profR d)` carrying the marks. -/
def markDom (d : ℕ) : TopologicalSpace.Opens (Rd d) := ⟨ball 0 (profR d), isOpen_ball⟩

/-- The Borel count built from a locality function `F` on `U` and a map `Ψ` from marks to `𝒟'(U)`. -/
def locCount {U V : TopologicalSpace.Opens (Rd d)} (F : DistOn U → Rd d → Rd d → ℝ≥0∞)
    (Ψ : DistOn V → DistOn U) (C : Set (Rd d)) : DistOn V × ℝ → ℕ∞ :=
  borelCount fun k (p : DistOn V × ℝ) => coverCond (exhaust (U : Set (Rd d))) (cdense C) (C = ∅) (· ∈ C)
    (F (Ψ p.1)) (ENNReal.ofReal p.2) k

theorem measurable_locCount {U V : TopologicalSpace.Opens (Rd d)} {F : DistOn U → Rd d → Rd d → ℝ≥0∞}
    (hF : Measurable F) {Ψ : DistOn V → DistOn U} (hΨ : Measurable Ψ) (C : Set (Rd d)) :
    Measurable (locCount F Ψ C) :=
  Coarse.measurable_borelCount fun k =>
    Coarse.measurableSet_coverCond (Θ := DistOn V × ℝ) (exhaust (U : Set (Rd d)))
      (E := fun _ => C = ∅) (A := fun x _ => x ∈ C) (ρ := fun p => F (Ψ p.1))
      (e := fun p => ENNReal.ofReal p.2) (Coarse.countable_cdense _) (MeasurableSet.const _)
      (fun _ _ => MeasurableSet.const _)
      (fun x y => (measurable_pi_apply y).comp ((measurable_pi_apply x).comp (hF.comp (hΨ.comp measurable_fst))))
      (ENNReal.measurable_ofReal.comp measurable_snd) k

/-- `Z ↦ Z|_U + c`. -/
def restrictAdd {U V : TopologicalSpace.Opens (Rd d)} (hUV : U ≤ V) (c : DistOn U) (Z : DistOn V) : DistOn U :=
  restrictOn hUV Z + c

theorem measurable_restrictAdd {U V : TopologicalSpace.Opens (Rd d)} (hUV : U ≤ V) (c : DistOn U) :
    Measurable (restrictAdd hUV c) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  simp only [restrictAdd, add_apply]
  exact ((measurable_distOn_apply φ).comp (measurable_restrictOn hUV)).add_const _

/-- **Locality of one internal count**: for a fixed continuous `f` and a cube `C` with `3C ⊆ V`, the count
`N_ε(C; D_{h+f}^{3C})` is a.s. (simultaneously in `ε`) a Borel function of `h|_V`. -/
theorem exists_local_tcountB (hD : IsStrongExpMetric d ξ Q D) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) {V : TopologicalSpace.Opens (Rd d)} {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s)
    (hUV : tripleCube a s ⊆ (V : Set (Rd d))) (f : C(Rd d, ℝ)) :
    ∃ G : DistOn V × ℝ → ℕ∞, Measurable G ∧
      ∀ᵐ ω ∂P, ∀ ε : ℝ, tcountB (D (addFun (h ω) f)) a s ε = G (restrictTo V (h ω), ε) := by
  have hU : IsOpen (tripleCube a s) := Scale.isOpen_tripleCube a s
  have hCU : cube a s ⊆ tripleCube a s := Scale.cube_subset_tripleCube hs
  have hh' : IsLGFPlusCont (fun ω => addFun (h ω) f) P := hh.addFun measurable_const
  obtain ⟨F, hFm, hF⟩ := hD.locality P _ hh' ⟨tripleCube a s, hU⟩
  have hUV' : (⟨tripleCube a s, hU⟩ : TopologicalSpace.Opens (Rd d)) ≤ V := hUV
  refine ⟨locCount F (restrictAdd hUV' (restrictTo _ (ofCont f))) (cube a s),
    measurable_locCount hFm (measurable_restrictAdd _ _) _, ?_⟩
  filter_upwards [hF, hD.length P _ hh'] with ω hω hL ε
  rw [tcountB_eq hL a hs]
  refine Coarse.eq_borelCount fun k => ?_
  rw [tcount, Coarse.internalCoverNum_le_iff_cond _ hL hU hCU]
  refine coverCond_congr (fun x hx j c hc => ?_) _ k
  have e : restrictAdd hUV' (restrictTo _ (ofCont f)) (restrictTo V (h ω)) =
      restrictTo ⟨tripleCube a s, hU⟩ (addFun (h ω) f) := by
    simp only [restrictAdd, restrictOn_restrictTo, addFun, restrictTo_add]
  rw [e]
  exact hω x (hCU (Coarse.cdense_subset _ hx)) c (Coarse.exhaust_subset _ j hc)

/-- **Locality of one mark coordinate** (smoothed counts). -/
theorem exists_local_scountB (hD : IsStrongExpMetric d ξ Q D) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) {V : TopologicalSpace.Opens (Rd d)} {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s)
    (hUV : tripleCube a s ⊆ (V : Set (Rd d))) {ρ : ℝ → ℝ} (hρ : Measurable ρ) (f : C(Rd d, ℝ)) (q : ℝ) :
    ∃ G : DistOn V → ℝ≥0∞, Measurable G ∧
      (fun ω => scountB ρ (D (addFun (h ω) f)) a s q) =ᵐ[P] fun ω => G (restrictTo V (h ω)) := by
  obtain ⟨G, hG, hGae⟩ := exists_local_tcountB (P := P) hD hh hs hUV f
  refine ⟨fun Z => ∫⁻ v, ENNReal.ofReal (ρ v) * (G (Z, v * q) : ℝ≥0∞), ?_, ?_⟩
  · have h1 := Coarse.measurable_lintegral_radius hG hρ.ennreal_ofReal
    exact h1.comp (measurable_id.prodMk measurable_const)
  filter_upwards [hGae] with ω hω
  simp only [scountB, hω]

/-- **The marks of §13 satisfy (Z1)–(Z3)** (radius `profR d + 2`, law `markLaw D ρ m`). -/
theorem isLocalMarks_fineMark [NeZero d] (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) {m : ℕ} (hm : 0 < m) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 ≤ ℓ) :
    IsLocalMarks P W (profR d + 2) t₀ ℓ (fineMark P W D ρ m t₀ ℓ) (markLaw D ρ m) := by
  have := hW.isProbabilityMeasure
  have ht : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  refine ⟨fun n => ?_, fun n x => ?_, fun n x => ?_⟩
  · exact (measurable_markMap hD.measurable hρ m).comp (MinkowskiContent.Field.measurable_fineShift_uncurry hW _)
  · refine measurable_pi_ennreal_of (mα := wnsSigma P W _ _) fun p => ?_
    obtain ⟨G, hG, hGae⟩ := exists_local_scountB (P := P) hD (MinkowskiContent.Field.isLGFPlusCont_fineShift hW
      (t₀ + n * ℓ) x) (V := markDom d) (uside_pos hm p.1) (tripleCube_ucorner_subset hm p.1) hρ
      (extendP profR_pos (gseq d p.2.1)) (p.2.2 : ℝ)
    refine measurable_wnsSigma_of_ae_eq ?_ ?_ hGae
    · exact (measurable_pi_apply p).comp ((measurable_markMap hD.measurable hρ m).comp
        (MinkowskiContent.Field.measurable_fineShift hW _ x))
    · exact hG.comp (MinkowskiContent.Profile.measurable_mark_wnsSigma hW (ht n) (R₀ := profR d)
        (subset_refl _) (by linarith) x)
  · rw [markLaw, ← MinkowskiContent.Field.map_fineShift_eq_fieldXLaw hW (ht n) x,
      Measure.map_map (measurable_markMap hD.measurable hρ m) (MinkowskiContent.Field.measurable_fineShift hW _ x)]
    rfl

end Marks

end MinkowskiContent.Cube
