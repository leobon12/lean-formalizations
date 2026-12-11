import PositiveQMetric.S17.PortMenus
import PositiveQMetric.S17.ChartPersistence

/-!
# SV-17.11: a finite rational port menu covering every limiting contact

Lemma 13.23, paper pp. 72–73, text lines 3844–3868. The contact image of a
compact family `K` of literal incoming codes is compact; finitely many
SV-17.10 contact charts cover it. Their (distinct) representative contacts get
pairwise disjoint open neighbourhoods (finite `T₂` separation), inside the data
buffer and the prescribed safe region; in each, SV-16.4
(`s16_exists_pendant_access`) gives a strict-side rational pendant arc with
short exterior access, using the representative incoming arm itself as the
nonconstant finite closed-exterior germ. Every contact of `K` then reaches
some exterior port with closed-exterior cost `< η/4 + η/2 < η`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

/-- The incoming arm itself is a nonconstant finite closed-exterior germ at its
collector contact, for the comparable metric `E`. -/
theorem exists_incoming_germ {d : ℕ} (D : LSCMetric (Space d)) (E : ExtMetric (Space d))
    {cstar C : ℝ} (hc : MetricComparable D.toExtMetric E cstar C) (V : RationalCube d)
    (c : ArmCollar (Space d)) (hcF : c.F = V.openSetᶜ)
    {P : C(unitInterval, Space d)} {ell : ℝ} (hP : Incoming D.toExtMetric c P ell) :
    ∃ γ : Path (E.pt (P 0)) (E.pt (P 1)), pathLength γ ≠ ∞ ∧
      ∀ t, E.val (γ t) ∉ V.openSet := by
  have hD := incoming_actual_curve D hP
  have hE := (hc.isCurve_iff _ 0 1).mp hD
  have hDfin : D.toExtMetric.len (armExtension P) 0 1 < ∞ :=
    (hP.length_le 0 1 zero_le_one).trans_lt ENNReal.ofReal_lt_top
  have hEfin := (hc.finiteLength_iff _ 0 1).mp hDfin
  obtain ⟨γ, hγlen, hγrange⟩ := exists_path_of_curve zero_le_one hE.2
  have h0 : armExtension P 0 = P 0 := by simpa using armExtension_apply P 0
  have h1 : armExtension P 1 = P 1 := by simpa using armExtension_apply P 1
  refine ⟨γ.cast (congrArg E.pt h0).symm (congrArg E.pt h1).symm, ?_, ?_⟩
  · change pathLength γ ≠ ∞
    rw [hγlen]
    exact hEfin.ne
  · intro t
    obtain ⟨r, hr, heq⟩ := hγrange (mem_range_self t)
    change E.val (γ t) ∉ V.openSet
    rw [← heq]
    change armExtension P r ∉ V.openSet
    rw [show armExtension P r = P ⟨r, hr⟩ from IccExtend_of_mem _ _ hr]
    have := (hP.1 ⟨r, hr⟩).2
    rw [hcF] at this
    exact this

/-- SV-17.11, limiting menu: a finite rational port menu whose ports are reached
from every contact of the compact code family `K` at closed-exterior cost `< η`. -/
theorem exists_portMenu_cover {d : ℕ} {Λ : Type*} (D : LSCMetric (Space d))
    (E : ExtMetric (Space d)) {cstar C C0 Cc Hc a : ℝ}
    (hc : MetricComparable D.toExtMetric E cstar C) (hC0 : 0 ≤ C0)
    (V : RationalCube d) (c : ArmCollar (Space d)) (hcF : c.F = V.openSetᶜ)
    (geometry : Λ → S16ClippedAnnulusGeometry d) (good : Set Λ) (unit : Λ → ℝ)
    (hdensity : S16AllPointClippedDensityInput V geometry good)
    (hsuccess : ClippedSymmetricConnectorInput E V geometry good C0)
    (hEuclidean : Continuous E.val) (hCc : 0 ≤ Cc) (hHc : 0 ≤ Hc) (ha : 0 < a)
    (hcore : S16AnchoredClippedCoreInput E V geometry good unit Cc Hc a)
    (K : Set (C(unitInterval, Space d) × ℝ)) (hK : IsCompact K)
    (hKin : ∀ z ∈ K, Incoming D.toExtMetric c z.1 z.2)
    (safe : Set (Space d)) (hsafe : IsOpen safe) (hKsafe : ∀ z ∈ K, z.1 0 ∈ safe)
    {η : ℝ} (hη : 0 < η) :
    ∃ M : FinitePortMenu E V c.U safe (η / 2),
      FinitePortMenu.CoversContacts (fun z : C(unitInterval, Space d) × ℝ => z.1 0) K M η := by
  classical
  -- the contact charts of SV-17.10
  have hchart : ∀ z : K, ∃ Hx : Set (Space d), IsOpen Hx ∧ z.1.1 0 ∈ Hx ∧
      ∀ (P : C(unitInterval, Space d)) (ellP : ℝ), Incoming D.toExtMetric c P ellP →
        P 0 ∈ Hx → ∃ γ : Path (E.pt (z.1.1 0)) (E.pt (P 0)),
          (∀ t, γ t ∈ E.pt '' (c.F ∩ c.U)) ∧ pathLength γ < ENNReal.ofReal (η / 4) :=
    fun z => contact_chart D E hc hC0 V c hcF geometry good hdensity hsuccess z.1.1
      (hKin z z.2) hη
  choose H hHopen hHmem hHchart using hchart
  have hcont : Continuous (fun z : C(unitInterval, Space d) × ℝ => z.1 0) :=
    (continuous_eval_const (0 : unitInterval)).comp continuous_fst
  have hcover : (fun z : C(unitInterval, Space d) × ℝ => z.1 0) '' K ⊆ ⋃ z : K, H z := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hHmem ⟨z, hz⟩⟩
  obtain ⟨t, ht⟩ := (hK.image hcont).elim_finite_subcover H hHopen hcover
  let reps : Finset (Space d) := t.image (fun z : K => z.1.1 0)
  obtain ⟨Ug, hUg, hUgdisj⟩ := (reps.finite_toSet).t2_separation
  have hrep : ∀ x : reps, ∃ z : K, z ∈ t ∧ z.1.1 0 = x.1 := fun x => by
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp x.2
    exact ⟨z, hz, hzx⟩
  choose zrep hzrep_t hzrep_eq using hrep
  let G : reps → Set (Space d) := fun x => Ug x.1 ∩ c.U ∩ safe
  have hGopen : ∀ x, IsOpen (G x) := fun x => ((hUg x.1).2.inter c.open_U).inter hsafe
  have hGmem : ∀ x : reps, x.1 ∈ G x := by
    intro x
    have hz := (zrep x).2
    have hU : (zrep x).1.1 0 ∈ c.U := c.K_subset_U ((hKin _ hz).1 0).1
    have hs : (zrep x).1.1 0 ∈ safe := hKsafe _ hz
    rw [hzrep_eq] at hU hs
    exact ⟨⟨(hUg x.1).1, hU⟩, hs⟩
  -- pendant witnesses (SV-16.4) at every representative contact
  have hpend : ∀ x : reps, Nonempty (S16PendantWitness E V x.1 (G x) (η / 2)) := by
    intro x
    have hz := (zrep x).2
    have hP := hKin _ hz
    obtain ⟨germ, hgfin, hgout⟩ := exists_incoming_germ D E hc V c hcF hP
    have hfr : (zrep x).1.1 0 ∈ frontier V.openSet := by
      simpa only [hcF, frontier_compl] using hP.2.1.2
    have hne : (zrep x).1.1 0 ≠ (zrep x).1.1 1 := fun h =>
      zero_ne_one (Incoming.injective hP h)
    have h := s16_exists_pendant_access E hEuclidean V geometry good unit hCc hHc ha hcore
      hdensity hfr hne germ hgfin hgout (G x) (hGopen x) (by rw [hzrep_eq]; exact hGmem x)
      (show (0 : ℝ) < η / 2 by positivity)
    rw [hzrep_eq x] at h
    exact h
  let M : FinitePortMenu E V c.U safe (η / 2) :=
    { representatives := reps
      neighborhood := G
      neighborhood_open := hGopen
      representative_mem := hGmem
      neighborhood_subset := fun x => fun y hy => ⟨hy.1.2, hy.2⟩
      neighborhood_disjoint := fun x y hxy =>
        ((hUgdisj x.2 y.2 (fun h => hxy (Subtype.ext h))).mono inter_subset_left
          inter_subset_left).mono inter_subset_left inter_subset_left
      port := fun x => Classical.choice (hpend x) }
  refine ⟨M, fun z hz => ?_⟩
  have hzc : z.1 0 ∈ ⋃ z' ∈ t, H z' := ht (mem_image_of_mem _ hz)
  obtain ⟨z', hz't, hmem⟩ : ∃ z' ∈ t, z.1 0 ∈ H z' := by
    simpa only [mem_iUnion, exists_prop] using hzc
  let x : reps := ⟨z'.1.1 0, Finset.mem_image_of_mem _ hz't⟩
  obtain ⟨γ1, hγ1in, hγ1len⟩ := hHchart z' z.1 z.2 (hKin z hz) hmem
  refine ⟨x, ?_⟩
  let W := M.port x
  let γ : Path (E.pt (z.1 0)) (E.pt (HigherDimLFPP.ratPt W.q)) := γ1.symm.trans W.access
  have hγin : ∀ s, γ s ∈ E.pt '' (V.openSetᶜ ∩ c.U) := by
    intro s
    have hz : γ s ∈ range γ := mem_range_self _
    simp only [γ] at hz
    rw [Path.trans_range, Path.symm_range] at hz
    rcases hz with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu]
      have := hγ1in u
      rwa [hcF] at this
    · rw [← hu]
      exact ⟨E.val (W.access u), ⟨(W.access_range u).2,
        (M.neighborhood_subset x ((W.access_range u).1)).1⟩, rfl⟩
  change internalEDist (E.pt '' (V.openSetᶜ ∩ c.U)) (E.pt (z.1 0))
    (E.pt (HigherDimLFPP.ratPt W.q)) < ENNReal.ofReal η
  calc internalEDist (E.pt '' (V.openSetᶜ ∩ c.U)) (E.pt (z.1 0))
        (E.pt (HigherDimLFPP.ratPt W.q)) ≤ pathLength γ := internalEDist_le_pathLength γ hγin
    _ = pathLength γ1 + pathLength W.access := by
      simp only [γ, pathLength_trans, pathLength_symm]
    _ < ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 2) :=
      ENNReal.add_lt_add hγ1len W.access_short
    _ ≤ ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- SV-17.11(5): each whole rational-endpoint pendant arc of a menu has open-buffer
recoveries in the approximating metrics (SV-17.8 / Lemma 12.8 with
Proposition 12.16), with the same rational endpoints, staying in its contact
neighbourhood (hence with the fixed wall clearances), and of length `< η` in all
late approximations. The recovered arcs need not be simple. -/
theorem eventually_port_recovery {d : ℕ} {En : ℕ → ExtMetric (Space d)}
    {E : ExtMetric (Space d)} (hEuclidean : Continuous E.val)
    (hrec : RationalBufferedWeightedRecoveryInput En E (Set.range HigherDimLFPP.ratPt))
    {V : RationalCube d} {U safe : Set (Space d)} {η : ℝ}
    (M : FinitePortMenu E V U safe η) (i : M.representatives) :
    ∃ Fn : ℕ → ℝ → Space d,
      (∀ n, (En n).IsCurve (Fn n) 0 1 ∧ ContinuousOn (Fn n) (Icc 0 1) ∧
        Fn n 0 = HigherDimLFPP.ratPt (M.port i).q ∧ Fn n 1 = HigherDimLFPP.ratPt (M.port i).p ∧
        MapsTo (Fn n) (Icc 0 1) (M.neighborhood i)) ∧
      ∀ᶠ n in atTop, (En n).len (Fn n) 0 1 < ENNReal.ofReal η := by
  let γ := (M.port i).pendant
  let P : ℝ → Space d := E.val ∘ γ.extend
  have hP : E.IsCurve P 0 1 := ⟨zero_le_one, γ.continuous_extend.continuousOn⟩
  have hPc : ContinuousOn P (Icc 0 1) := (hEuclidean.comp γ.continuous_extend).continuousOn
  have hlen : E.len P 0 1 = pathLength γ := rfl
  have hfin : E.len P 0 1 < ∞ := by rw [hlen]; exact (M.port i).pendant_short.trans ENNReal.ofReal_lt_top
  have hP0 : P 0 = HigherDimLFPP.ratPt (M.port i).q := by simp [P, γ]
  have hP1 : P 1 = HigherDimLFPP.ratPt (M.port i).p := by simp [P, γ]
  have hPU : MapsTo P (Icc 0 1) (M.neighborhood i) := by
    intro t ht
    change E.val (γ.extend t) ∈ _
    rw [Path.extend_apply γ ht]
    exact (M.port i).pendant_range _
  obtain ⟨Pn, hPn, -, hlim, -⟩ := hrec P hP hPc hfin (by rw [hP0]; exact ⟨_, rfl⟩)
    (by rw [hP1]; exact ⟨_, rfl⟩) (M.neighborhood i) (M.neighborhood_open i) hPU 0 Fin.elim0
  refine ⟨Pn, fun n => ⟨(hPn n).1, (hPn n).2.1, (hPn n).2.2.1.trans hP0, (hPn n).2.2.2.1.trans hP1,
    (hPn n).2.2.2.2⟩, ?_⟩
  rw [hlen] at hlim
  exact hlim.eventually (gt_mem_nhds (M.port i).pendant_short)

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.exists_incoming_germ
#print axioms PositiveQMetric.S17.exists_portMenu_cover
#print axioms PositiveQMetric.S17.eventually_port_recovery
