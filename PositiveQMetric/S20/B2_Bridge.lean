import PositiveQMetric.S20.B2_Geodesics
import PositiveQMetric.S20.Connectors

/-!
# Arc operations and geodesic bridges (SV-20.10, first paragraph)

Paper p. 92, text lines 4829–4834. Joining two simple arcs that meet only at the junction,
reversing an arc, cutting a simple arc out of a canonical geodesic, and the B.8 side bridge
of SV-20.6 (`s20_side_bridge`) in the geodesic form: the intrinsic connecting path is first
replaced by a chain of canonical geodesics in the same open complement
(`s20_geodesic_chain`), so the bridge is covered by finitely many geodesics.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

section Arcs
variable {X : Type*} [TopologicalSpace X] {E : ExtMetric X}

/-- Two simple arcs meeting only at the junction join to a simple arc. -/
theorem s20_arc_join (a b : S16JoiningArc E) (hab : a.curve 1 = b.curve 0)
    (hmeet : ∀ z ∈ a.carrier, z ∈ b.carrier → z = a.curve 1) :
    ∃ c : S16JoiningArc E, c.curve 0 = a.curve 0 ∧ c.curve 1 = b.curve 1 ∧
      c.carrier = a.carrier ∪ b.carrier := by
  let P := a.subpath le_rfl le_rfl zero_le_one
  have hPinj : Function.Injective P := a.subpath_injective le_rfl le_rfl zero_lt_one
  have hPlen : pathLength P ≠ ∞ := by rw [S16JoiningArc.subpath_length]; exact a.finite
  have hPrange : E.val '' range P = a.carrier := a.subpath_range le_rfl le_rfl zero_le_one
  let Q0 := b.subpath le_rfl le_rfl zero_le_one
  have hQ0inj : Function.Injective Q0 := b.subpath_injective le_rfl le_rfl zero_lt_one
  have hQ0len : pathLength Q0 ≠ ∞ := by rw [S16JoiningArc.subpath_length]; exact b.finite
  have hQ0range : E.val '' range Q0 = b.carrier := b.subpath_range le_rfl le_rfl zero_le_one
  let Q : Path (E.pt (a.curve 1)) (E.pt (b.curve 1)) := Q0.cast (congrArg E.pt hab) rfl
  have hQinj : Function.Injective Q := hQ0inj
  have hQlen : pathLength Q ≠ ∞ := hQ0len
  have hQrange : E.val '' range Q = b.carrier := hQ0range
  have hint (s t : unitInterval) (hst : P s = Q t) : P s = E.pt (a.curve 1) := by
    have h1 : E.val (P s) ∈ a.carrier := hPrange ▸ mem_image_of_mem E.val (mem_range_self s)
    have h2 : E.val (Q t) ∈ b.carrier := hQrange ▸ mem_image_of_mem E.val (mem_range_self t)
    rw [← hst] at h2
    exact hmeet _ h1 h2
  let R := P.trans Q
  have hRinj := s16_injective_path_trans P Q hPinj hQinj hint
  have hRlen : pathLength R ≠ ∞ := by
    rw [pathLength_trans]
    exact ENNReal.add_ne_top.mpr ⟨hPlen, hQlen⟩
  refine ⟨S16JoiningArc.ofPath R hRinj hRlen, S16JoiningArc.ofPath_zero _ _ _,
    S16JoiningArc.ofPath_one _ _ _, ?_⟩
  rw [S16JoiningArc.ofPath_carrier, Path.trans_range, image_union, hPrange, hQrange]

/-- The reversed arc. -/
theorem s20_arc_reverse (a : S16JoiningArc E) :
    ∃ c : S16JoiningArc E, c.curve 0 = a.curve 1 ∧ c.curve 1 = a.curve 0 ∧
      c.carrier = a.carrier := by
  let P := (a.subpath le_rfl le_rfl zero_le_one).symm
  have hPinj : Function.Injective P :=
    (a.subpath_injective le_rfl le_rfl zero_lt_one).comp unitInterval.symm_involutive.injective
  have hPlen : pathLength P ≠ ∞ := by
    rw [pathLength_symm, S16JoiningArc.subpath_length]
    exact a.finite
  refine ⟨S16JoiningArc.ofPath P hPinj hPlen, S16JoiningArc.ofPath_zero _ _ _,
    S16JoiningArc.ofPath_one _ _ _, ?_⟩
  rw [S16JoiningArc.ofPath_carrier, Path.symm_range, S16JoiningArc.subpath_range]
  rfl

end Arcs

variable {d : ℕ}

/-- A simple arc cut out of a unit-speed canonical geodesic. -/
theorem s20_arc_of_unitGeodesic {E : ExtMetric (Space d)} {J : ℝ → Space d} {ℓ : ℝ}
    (hJ : S20UnitGeodesic E J ℓ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ ℓ) :
    ∃ c : S16JoiningArc E, c.curve 0 = J a ∧ c.curve 1 = J b ∧ c.carrier = J '' Icc a b := by
  set φ : ℝ → ℝ := fun u => a + u * (b - a) with hφ
  have hφc : Continuous φ := continuous_const.add (continuous_id.mul continuous_const)
  have hφm : MonotoneOn φ (Icc 0 1) := fun u _ v _ huv => by
    simp only [φ]
    nlinarith
  have hφmaps : MapsTo φ (Icc 0 1) (Icc 0 ℓ) := fun u hu => by
    simp only [φ]
    constructor <;> nlinarith [hu.1, hu.2]
  have hφimg : φ '' Icc 0 1 = Icc a b := by
    rw [hφc.continuousOn.image_Icc_of_monotoneOn zero_le_one hφm]
    simp [φ]
  have hlen : E.len (J ∘ φ) 0 1 = E.len J a b := by
    change curveLength ((E.pt ∘ J) ∘ φ) 0 1 = curveLength (E.pt ∘ J) a b
    rw [curveLength_comp_of_continuousOn_monotoneOn _ zero_le_one hφc.continuousOn hφm]
    simp [φ]
  let c : S16JoiningArc E :=
    { curve := J ∘ φ
      isCurve := ⟨zero_le_one, hJ.2.2.1.2.comp hφc.continuousOn hφmaps⟩
      injective := by
        intro u hu v hv huv
        have := hJ.injOn (hφmaps hu) (hφmaps hv) huv
        simp only [φ] at this
        have hba : b - a ≠ 0 := by linarith
        have := mul_right_cancel₀ hba (add_left_cancel this)
        exact this
      finite := by
        rw [hlen, hJ.len ha hab.le hb]
        exact ENNReal.ofReal_ne_top }
  refine ⟨c, by simp [c, φ], by simp [c, φ], ?_⟩
  change (J ∘ φ) '' Icc 0 1 = _
  rw [image_comp, hφimg]

/-- **Geodesic side bridge.** The bridge of SV-20.6 (`s20_side_bridge`), built from a chain of
canonical geodesics: it is covered by finitely many geodesics. -/
theorem s20_geodesic_side_bridge (hd : 3 ≤ d) (E : ExtMetric (Space d))
    (hgeo : S18UnitSpeedGeodesicInput E)
    (hElsc : LowerSemicontinuous fun p : Space d × Space d => E p)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    {Ω : Set (Space d)} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (Z : Fin 3 → Set (Space d)) (hZ : ∀ i, Appendix.IsEmbeddedIntervalSubset (Z i))
    {F : Set (Space d)} (hF : IsClosed F) (hFZ : F ∩ Ω ⊆ ⋃ i, Z i)
    {M C : Set (Space d)} (hM : IsClosed M) (hC : IsClosed C) (hMC : Disjoint M C)
    {x y : Space d} (hxΩ : x ∈ Ω) (hxF : x ∉ F) (hyΩ : y ∈ Ω) (hyF : y ∉ F)
    (hxC : x ∈ C) (hyM : y ∈ M) (hx : E.Nonsingular x) (hy : E.Nonsingular y) :
    ∃ e : S16JoiningArc E, e.curve 0 ∈ M ∧ e.curve 1 ∈ C ∧ e.carrier ⊆ Ω \ F ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, e.curve t ∉ M ∧ e.curve t ∉ C) ∧ S20GeoCovered E e.carrier := by
  classical
  have hEuclidean : Continuous E.val := hgeo.1
  have hK : F ∩ Ω ⊆ (⋃ i ∈ (Finset.univ : Finset (Fin 3)), Z i) ∩ Ω := by
    intro z hz
    refine ⟨?_, hz.2⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hFZ hz)
    exact mem_biUnion (Finset.mem_univ i) hi
  have hKcl : IsClosed ((↑) ⁻¹' (F ∩ Ω) :
      Set ↥(Ω ∩ ⋃ i ∈ (Finset.univ : Finset (Fin 3)), Z i)) := by
    have : ((↑) ⁻¹' (F ∩ Ω) : Set ↥(Ω ∩ ⋃ i ∈ (Finset.univ : Finset (Fin 3)), Z i)) =
        (↑) ⁻¹' F := by
      ext z
      exact ⟨fun h => h.1, fun h => ⟨h, z.2.1⟩⟩
    rw [this]
    exact hF.preimage continuous_subtype_val
  obtain ⟨hGo, hGc⟩ := intervalObstacle_complement_connected hd hΩ hΩc Finset.univ Z
    (fun i _ => hZ i) hK hKcl
  have hGeq : Ω \ (F ∩ Ω) = Ω \ F := by
    ext z
    simp only [Set.mem_sdiff, mem_inter_iff, not_and]
    exact ⟨fun h => ⟨h.1, fun hz => h.2 hz h.1⟩, fun h => ⟨h.1, fun hz _ => h.2 hz⟩⟩
  rw [hGeq] at hGo hGc
  obtain ⟨P, hPG, hPfin⟩ := s16_nonsingular_rectifiable_connected E hbox hdense hGo hGc
    ⟨y, hyΩ, hyF⟩ ⟨x, hxΩ, hxF⟩ hy hx
  let P' : ℝ → Space d := fun t => E.val (P.extend t)
  have hP' : E.IsCurve P' 0 1 := ⟨zero_le_one, P.continuous_extend.continuousOn⟩
  have hP'fin : E.len P' 0 1 ≠ ∞ := hPfin
  have hP'c : ContinuousOn P' (Icc 0 1) := hEuclidean.comp_continuousOn hP'.2
  have hP'G : MapsTo P' (Icc 0 1) (Ω \ F) := fun t _ => hPG _
  obtain ⟨P'', hP'', hP''c, hP''fin, hP''0, hP''1, hP''G, hP''cov⟩ :=
    s20_geodesic_chain hgeo hElsc hGo hP' hP'c hP'fin hP'G
  have hP''0' : P'' 0 = y := by rw [hP''0]; simp [P']
  have hP''1' : P'' 1 = x := by rw [hP''1]; simp [P']
  obtain ⟨e, he0, he1, hecar, hemiss⟩ := s16_normalized_bridge E hEuclidean hP'' hP''fin
    hM hC hMC (hP''0' ▸ hyM) (hP''1' ▸ hxC)
  refine ⟨e, he0, he1, ?_, hemiss, hP''cov.mono hecar⟩
  intro z hz
  obtain ⟨t, ht, rfl⟩ := hecar hz
  exact hP''G ht

end PositiveQMetric
