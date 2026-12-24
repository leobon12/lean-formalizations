import StrongConfluence.MshLocal
import StrongConfluence.ScaCross
import PositiveQMetric.Appendix.A78

/-!
# The mesh, part 1: the marked points of the mesh

`pt ξ q ρ D S z r ω`, the marked point of the site `z` at the scale `r`: `z + r·sel(c)`, `c` the code on `box0 d = cbox 0 (1/10)` of the stripped metric in the coordinates `z + r·`. `sel : LSCOn (box0 d) → box0 d` is one Borel map
for all sites and scales; it selects a point which has finite distance IN the box to another point. (Only this property is used, and the Borel
selection theorem gives it at once: the law of the code is the same for all `(z,r)`.)

* `pt_mem` (every `ω`): `pt ∈ cbox z (r/10)`; `pt_finite`: a.s. `pt` has finite distance to another point in this box; `pt_mem_finitePoints`: `pt ∈ 𝒞`.
* `pt_local`: a function of the noise in `𝒲(cbox z (r/10), r)`.
* `pt_zoom`: the points of the setup `zoom S z r.2`; `pt_eq_pull`: `pt` from the codes of ONE setup.
* `law_codes`: `Sca.law_strip` without weights.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem
open NonposCharge hiding cbox_mono isCompact_cbox
open HigherDimLFPP.DGZ (cbox obox)
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Msh

variable {d : ℕ}

/-- the closed cube as a closed set -/
def bx (z : Space d) (r : ℝ) : Closeds (Space d) := ⟨cbox z r, isClosed_cbox z r⟩

variable (d) in
/-- the little box in unit coordinates -/
def box0 : Closeds (Space d) := bx 0 (1 / 10)

theorem zero_mem_box0 : (0 : Space d) ∈ box0 d := fun i => by simp

instance : Nonempty (box0 d) := ⟨⟨0, zero_mem_box0⟩⟩

theorem polish_code {F : Closeds (Space d)} : PolishSpace (LSCOn F) := by
  have := (lscOn_compact_metrizable F).1
  have := (lscOn_compact_metrizable F).2
  let _ := metrizableSpaceMetric (LSCOn F)
  infer_instance

/-- the relation "`x` has finite distance to another point" is analytic -/
theorem analytic_rel (F : Closeds (Space d)) : AnalyticSet {p : LSCOn F × F | ∃ y : F, y ≠ p.2 ∧ p.1 (p.2, y) < ∞} := by
  have := polish_code (F := F)
  have := secondCountable_code F
  have : PolishSpace F := F.isClosed.polishSpace
  have h1 : MeasurableSet {p : LSCOn F × (F × F) | p.2.2 ≠ p.2.1 ∧ p.1 p.2 < ∞} :=
    ((isClosed_eq (continuous_snd.comp continuous_snd) (continuous_fst.comp continuous_snd)).measurableSet.compl).inter (measurableSet_lt (measurable_codeAt F) measurable_const)
  have h2 := h1.analyticSet.image_of_continuous (f := fun p : LSCOn F × (F × F) => (p.1, p.2.1)) (by fun_prop)
  convert h2 using 1
  ext ⟨f, x⟩
  constructor
  · rintro ⟨y, h⟩; exact ⟨(f, (x, y)), h, rfl⟩
  · rintro ⟨⟨f', x', y⟩, h, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact ⟨y, h⟩

variable [NeZero d] {K : NoiseKernel d} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

theorem code_one (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) {r : ℝ} (hr : 0 < r) (F : Closeds (Space d)) : ∀ᵐ ω ∂P, code F (weylMet (strip ξ q ρ D S r ω) fun _ => 1) = code F (strip ξ q ρ D S r ω) :=
  (strip_reg hD S hr).mono fun _ h => code_congr (Tkt.inMet_weylMet_of_eq_one h continuous_const (fun _ => one_pos) fun _ _ => rfl)

/-- the values of the code of `𝓛_r` -/
theorem code_strip_apply_one (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) {r : ℝ} (hr : 0 < r) {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) :
    ∀ᵐ ω ∂P, ∀ x : F × F, code F (strip ξ q ρ D S r ω) x = intDist (strip ξ q ρ D S r ω) F x.1 x.2 := by
  filter_upwards [code_strip_apply hD S hr hF (w := fun _ => 1) continuous_const fun _ => one_pos, code_one hD S hr F, strip_reg hD S hr] with ω h1 h2 h3 x
  rw [← h2, h1 x, strip_one S h3]

/-- `Sca.law_strip` without weights -/
theorem law_codes {ι : Type*} [Countable ι] {F : ι → Closeds (Space d)} (hF : ∀ i, IsCompact (F i : Set (Space d))) {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (S' : Setup K P') :
    AEMeasurable (fun ω => (all S ω, fun i => code (F i) (strip ξ q ρ D S (s i) ω))) P ∧
    P.map (fun ω => (all S ω, fun i => code (F i) (strip ξ q ρ D S (s i) ω))) = P'.map fun ω => (all S' ω, fun i => code (F i) (strip ξ q ρ D S' (s i) ω)) := by
  have h := Sca.law_strip hF (w := fun _ _ => 1) (fun _ => continuous_const) (fun _ _ => one_pos) hs hD S S'
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), (fun ω => (all S ω, Sca.pack ξ q ρ D F (fun _ _ => 1) s S ω)) =ᵐ[P] fun ω => (all S ω, fun i => code (F i) (strip ξ q ρ D S (s i) ω)) := fun S => by
    filter_upwards [ae_all_iff.2 fun i => code_one hD S (hs i) (F i)] with ω h1 using Prod.ext rfl (funext h1)
  exact ⟨h.1.congr (key S), (Measure.map_congr (key S)).symm.trans (h.2.trans (Measure.map_congr (key S')))⟩

/-! ### The selection -/

/-- the property of the selection -/
def IsSel (K : NoiseKernel d) (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (α : LSCOn (box0 d) → box0 d) : Prop :=
  Measurable α ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∃ y : Space d, y ≠ α (code (box0 d) (strip ξ q ρ D S 1 ω)) ∧
    intDist (strip ξ q ρ D S 1 ω) (cbox 0 (1 / 10)) (α (code (box0 d) (strip ξ q ρ D S 1 ω))) y < ∞

theorem strip_hasPath (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) {r : ℝ} (hr : 0 < r) : ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty → ∀ F, U ⊆ F → IsCompact F → HasPath (strip ξ q ρ D S r ω) F := by
  have := isProb S
  filter_upwards [ae_hasPath (NeZero.one_le (n := d)) hD P _ (isWholeSpaceField S), strip_lt_top hD S hr] with ω h1 h2 U hU hne F hUF hF
  obtain ⟨x, y, hxy, h⟩ := (h1 U hU hne).mono hUF
  exact ⟨x, y, hxy, (h2 F hF x y).2 h⟩

theorem exists_isSel (hD : IsExponentialMetric ξ q ρ D) (K : NoiseKernel d) : ∃ α, IsSel K ξ q ρ D α := by
  have := polish_code (F := box0 d)
  have : PolishSpace (box0 d) := (box0 d).isClosed.polishSpace
  have hF : IsCompact ((box0 d : Closeds (Space d)) : Set (Space d)) := isCompact_cbox 0 _
  have hl := fun {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) => law_codes (F := fun _ : Unit => box0 d) (fun _ => hF) (fun _ => one_pos) hD S (canon K)
  let π : All d × (Unit → LSCOn (box0 d)) → LSCOn (box0 d) := fun p => p.2 ()
  have hπ : Measurable π := (measurable_pi_apply ()).comp measurable_snd
  have := isProb (canon K)
  obtain ⟨α, hα, h⟩ := Appendix.lemmaA8_selection_borel_version (analytic_rel (box0 d)) (((P₀ d).map fun ω => (all (canon K) ω, fun _ : Unit => code (box0 d) (strip ξ q ρ D (canon K) 1 ω))).map π)
  refine ⟨α, hα, fun {Ω} _ {P} S => ?_⟩
  rw [← (hl S).2] at h
  have h1 := ae_of_ae_map (hl S).1 (ae_of_ae_map hπ.aemeasurable h)
  filter_upwards [h1, code_strip_apply_one hD S one_pos hF, strip_hasPath hD S one_pos] with ω h2 h3 h4
  obtain ⟨p, hp, hp'⟩ := (mem_codeSet_iff (F := box0 d) h3).2 (h4 (obox 0 (1 / 10)) (isOpen_obox 0 _) ⟨0, fun i => by simp⟩ _ (obox_subset_cbox 0 _) hF)
  obtain ⟨y, hy, hy'⟩ := h2 ⟨(_, p.1), ⟨p.2, hp.symm, hp'⟩, rfl⟩
  refine ⟨y, fun e => hy (Subtype.ext e), ?_⟩
  exact (h3 (_, y)).symm.trans_lt hy'

variable (K ξ q ρ D) in
/-- **the Borel selection**, one map for all sites and scales -/
def sel : LSCOn (box0 d) → box0 d := by
  classical exact if h : ∃ α, IsSel K ξ q ρ D α then h.choose else fun _ => ⟨0, zero_mem_box0⟩

theorem isSel (hD : IsExponentialMetric ξ q ρ D) (K : NoiseKernel d) : IsSel K ξ q ρ D (sel K ξ q ρ D) := by
  rw [sel, dite_eq_left (exists_isSel hD K)]; exact (exists_isSel hD K).choose_spec

/-! ### The marked points -/

/-- **The marked point of the site `z` at the scale `r`.** -/
def pt (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (z : Space d) (r : PosReal) (ω : Ω) : Space d :=
  z + (r : ℝ) • (sel K ξ q ρ D (code (box0 d) (strip ξ q ρ D (zoom S z r.2) 1 ω)) : Space d)

theorem pt_mem (S : Setup K P) (z : Space d) (r : PosReal) (ω : Ω) : pt ξ q ρ D S z r ω ∈ cbox z (r / 10 : ℝ) := by
  have h := image_cbox z r.2 (1 / 10)
  rw [mul_one_div] at h
  rw [← h]; exact ⟨_, (sel K ξ q ρ D _).2, rfl⟩

/-- the stripped metric of `zoom` in a cube -/
theorem zoom_intDist (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z : Space d) (r s : PosReal) : ∀ᵐ ω ∂P, ∀ (F : Set (Space d)) (u v : Space d),
    intDist (strip ξ q ρ D (zoom S z r.2) s ω) F u v = intDist (strip ξ q ρ D S (r * s : ℝ) ω) ((fun x => z + (r : ℝ) • x) '' F) (z + (r : ℝ) • u) (z + (r : ℝ) • v) :=
  (Sca.strip_zoom hD S z r.2 s.2).mono fun ω h F u v => by
    rw [h, NonposCharge.Proofs.affMet_intDist, Positive.val_one, ENNReal.ofReal_one, one_mul]; rfl

/-- **a.s. the marked point has finite distance to another point in its little box** -/
theorem pt_finite (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z : Space d) (r : PosReal) :
    ∀ᵐ ω ∂P, ∃ y, y ≠ pt ξ q ρ D S z r ω ∧ intDist (strip ξ q ρ D S r ω) (cbox z (r / 10 : ℝ)) (pt ξ q ρ D S z r ω) y < ∞ := by
  filter_upwards [(isSel hD K).2 (zoom S z r.2), zoom_intDist hD S z r 1] with ω ⟨y, h1, h2⟩ h3
  refine ⟨z + (r : ℝ) • y, fun e => h1 ((NonposCharge.Proofs.affE r z).injective e), ?_⟩
  have h4 := h3 (cbox 0 (1 / 10)) (sel K ξ q ρ D (code (box0 d) (strip ξ q ρ D (zoom S z r.2) 1 ω))) y
  rw [image_cbox z r.2, mul_one_div, Positive.val_one, mul_one] at h4
  rw [pt, ← h4]; exact h2

/-- **a.s. `a_{k,z} ∈ 𝒞`** -/
theorem pt_mem_finitePoints (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z : Space d) (r : PosReal) : ∀ᵐ ω ∂P, pt ξ q ρ D S z r ω ∈ finitePoints (nrm ξ ρ D (field S ω)).toExtMetric := by
  filter_upwards [pt_finite hD S z r, strip_lt_top hD S r.2] with ω ⟨y, h1, h2⟩ h3
  exact mem_finitePoints h1 ((h3 _ (isCompact_cbox z _) _ _).1 h2)

/-- **the marked point is a function of the noise in `{t < r}` near `cbox z (r/10)`** -/
theorem pt_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (z : Space d) (r : PosReal) :
    ∃ G : Ω → Space d, Measurable[noiseBlockSigma P S.W (region c (cbox z (r / 10 : ℝ)) r)] G ∧ ∀ᵐ ω ∂P, pt ξ q ρ D S z r ω = G ω := by
  obtain ⟨G, h1, h2⟩ := code_local_one hd hD hc (zoom S z r.2) one_pos (F := box0 d) (isCompact_cbox 0 _)
  have e : (fun x => z + (r : ℝ) • x) '' ((box0 d : Closeds (Space d)) : Set (Space d)) = cbox z (r / 10 : ℝ) := by
    have h := image_cbox z r.2 (1 / 10); rwa [mul_one_div] at h
  rw [noiseBlockSigma_zoom, e, mul_one] at h1
  refine ⟨fun ω => z + (r : ℝ) • (sel K ξ q ρ D (G ω) : Space d), ?_, h2.mono fun ω h => by rw [pt, h]⟩
  have h3 : Measurable fun f => z + (r : ℝ) • (sel K ξ q ρ D f : Space d) := by
    have h4 : Measurable fun f => (sel K ξ q ρ D f : Space d) := measurable_subtype_coe.comp (isSel hD K).1
    have h5 : Continuous fun x : Space d => z + (r : ℝ) • x := by fun_prop
    exact h5.measurable.comp h4
  exact h3.comp h1

/-- **the marked points in the coordinates `z + r·`** -/
theorem pt_zoom (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z y : Space d) (r s : PosReal) :
    ∀ᵐ ω ∂P, pt ξ q ρ D S (z + (r : ℝ) • y) (r * s) ω = z + (r : ℝ) • pt ξ q ρ D (zoom S z r.2) y s ω := by
  filter_upwards [Sca.Crs.strip_zoom_zoom hD S z y r.2 s.2 one_pos, Sca.strip_zoom hD (zoom S z r.2) y s.2 one_pos] with ω h1 h2
  have e : strip ξ q ρ D (zoom S (z + (r : ℝ) • y) (r * s).2) 1 ω = strip ξ q ρ D (zoom (zoom S z r.2) y s.2) 1 ω := h1.trans h2.symm
  rw [pt, pt, e, smul_add, smul_smul, add_assoc]; rfl

/-! ### The marked point from the codes of one setup -/

/-- the map `x ↦ y + sx` from the little box -/
def emb (y : Space d) (s : PosReal) (x : box0 d) : bx y (s / 10 : ℝ) := ⟨y + (s : ℝ) • (x : Space d), by
  have h := image_cbox y s.2 (1 / 10)
  rw [mul_one_div] at h
  change _ ∈ cbox y (s / 10 : ℝ)
  rw [← h]; exact ⟨x, x.2, rfl⟩⟩

omit [NeZero d] in
theorem continuous_emb (y : Space d) (s : PosReal) : Continuous (emb y s) := by
  have h : Continuous fun x : box0 d => y + (s : ℝ) • (x : Space d) := by fun_prop
  exact h.subtype_mk _

/-- the code in the coordinates `y + s·` -/
def pull (y : Space d) (s : PosReal) (f : LSCOn (bx y (s / 10 : ℝ))) : LSCOn (box0 d) := ⟨fun p => f (emb y s p.1, emb y s p.2), f.2.comp (((continuous_emb y s).comp continuous_fst).prodMk ((continuous_emb y s).comp continuous_snd))⟩

omit [NeZero d] in
theorem measurable_pull (y : Space d) (s : PosReal) : Measurable (pull y s) := by
  have := secondCountable_code (bx y (s / 10 : ℝ))
  refine measurable_of_lsc ?_
  exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp (continuous_fst.prodMk (((continuous_emb y s).comp (continuous_fst.comp continuous_snd)).prodMk ((continuous_emb y s).comp (continuous_snd.comp continuous_snd))))

theorem pt_eq_pull (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (y : Space d) (s : PosReal) :
    ∀ᵐ ω ∂P, pt ξ q ρ D S y s ω = y + (s : ℝ) • (sel K ξ q ρ D (pull y s (code (bx y (s / 10 : ℝ)) (strip ξ q ρ D S s ω))) : Space d) := by
  filter_upwards [zoom_intDist hD S y s 1, code_strip_apply_one hD (zoom S y s.2) one_pos (F := box0 d) (isCompact_cbox 0 _), code_strip_apply_one hD S s.2 (F := bx y (s / 10 : ℝ)) (isCompact_cbox y _)] with ω h1 h2 h3
  rw [pt]; congr 4
  refine Appendix.EpigraphFun.ext fun p => ?_
  refine (h2 p).trans (Eq.trans ?_ (h3 (emb y s p.1, emb y s p.2)).symm)
  have h4 := h1 (cbox 0 (1 / 10)) p.1 p.2
  rw [image_cbox y s.2, mul_one_div, Positive.val_one, mul_one] at h4
  exact h4

end StrongConfluence.Msh
