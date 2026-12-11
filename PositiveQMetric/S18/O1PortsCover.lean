import PositiveQMetric.S18.O1RealParts
import PositiveQMetric.S17.ContactCharts

/-!
# O1-Ports, part 1: Lemma 13.23's port menu, the deterministic cover step

Lemma 13.28's piece (ii) (`O1PortsInputAll`, `S18/O1RealParts.lean`) asks for a port menu `O1PortMenu` with a
deterministic bound on the number of arcs. This file proves the **deterministic** part of the paper's argument
(4144–4148 with Lemmas 13.16, 13.21–13.23) for an **arbitrary extended metric `E'`** and a **prescribed success set**
`good` of a finite clipped-annulus menu, so that it applies verbatim to limit pairs with retained success bits
(QAUDIT-9 §N, N4.4–N4.5c):

* `O1PortPre` — a pre-menu: pairwise disjoint neighbourhoods in the access collar `7/4 < |u| < 5`, each with an
  injective pendant `E'`-path from a root `q` to a rational interior port `p` (`7/4 < |p| < 2`), of length `≤ tol`,
  and every contact within closed-exterior (`2 ≤ |u| < 5`) internal distance `< tol` of a root;
* `o1ports_menu_of_pre` — every pre-menu gives an `O1PortMenu` with the same number of arcs: the layer depth `s` is
  chosen **after** the ports (below every port, `s < 1/4`), so the closed-exterior access is inside the layer
  `2 − s < |u| < 5`;
* `o1ports_pre_of_charts` — the cover step. Representatives are indexed by the menu: one contact in the hole of
  each successful menu annulus that holds a contact. Any other contact in the same hole is joined to it inside
  the closed exterior by the clipped all-arm connector (`S15.AllArmAnnulus`, via S17's landed
  `contact_cost_of_finite_chart` with one annulus), using short initial arm segments. Representatives are
  distinct points, so they get disjoint neighbourhoods (finite T₂ separation), each holding a pendant. **The
  number of arcs is at most the menu size `m`**: this is the paper's "deterministic bound on the number of contact
  representatives at a fixed access tolerance" (4146–4147).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

section Pre

variable {d : ℕ}

/-- The closed exterior part of the access collar, in unit coordinates: `2 ≤ |u| < 5`. -/
def o1portsExt : Set (Space d) := {u | 2 ≤ cubicalRadius u ∧ cubicalRadius u < 5}

/-- **A pendant at `x` inside `G`** (Lemma 13.16's output at one contact): a root `q`, a rational interior port
`p` with `7/4 < |p| < 2`, an injective `E'`-path from `q` to `p` of length `≤ tol` inside `G` and the access
collar, and closed-exterior access from `x` to `q` of length `< tol/2`. -/
def O1PendantAt (E' : ExtMetric (Space d)) (w : Space d) (r tol : ℝ) (x : Space d) (G : Set (Space d)) :
    Prop :=
  ∃ (q : Space d) (p : Fin d → ℚ) (pend : Path (E'.pt q) (E'.pt (ratPt p))),
    ratPt p ∈ t18o1Pt w r '' o1pShell (7 / 4) 2 ∧ Function.Injective pend ∧
    (∀ t, E'.val (pend t) ∈ G ∩ t18o1Pt w r '' o1pShell (7 / 4) 5) ∧
    pathLength pend ≤ ENNReal.ofReal tol ∧
    ∃ acc : Path (E'.pt x) (E'.pt q), (∀ t, E'.val (acc t) ∈ t18o1Pt w r '' o1portsExt) ∧
      pathLength acc < ENNReal.ofReal (tol / 2)

/-- **A pre-menu** indexed by `ι`: disjoint neighbourhoods in the access collar, each with an injective pendant
from a root to a rational interior port, and closed-exterior coverage of every contact. -/
structure O1PortPre (E' : ExtMetric (Space d)) (w : Space d) (r tol : ℝ)
    (eX : Set (Space d × Space d)) (ι : Type) where
  G : ι → Set (Space d)
  hGdisj : Pairwise fun i j => Disjoint (G i) (G j)
  hGcol : ∀ i, G i ⊆ t18o1Pt w r '' o1pShell (7 / 4) 5
  q : ι → Space d
  p : ι → Fin d → ℚ
  hp : ∀ i, ratPt (p i) ∈ t18o1Pt w r '' o1pShell (7 / 4) 2
  pend : ∀ i, Path (E'.pt (q i)) (E'.pt (ratPt (p i)))
  hinj : ∀ i, Function.Injective (pend i)
  hrange : ∀ i t, E'.val (pend i t) ∈ G i
  hlen : ∀ i, pathLength (pend i) ≤ ENNReal.ofReal tol
  hcover : ∀ xy ∈ eX,
    (∃ i, internalEDist (E'.pt '' (t18o1Pt w r '' o1portsExt)) (E'.pt xy.1) (E'.pt (q i)) <
      ENNReal.ofReal tol) ∧
    (∃ i, internalEDist (E'.pt '' (t18o1Pt w r '' o1portsExt)) (E'.pt xy.2) (E'.pt (q i)) <
      ENNReal.ofReal tol)

/-- An injective finite-length path as a joining arc. -/
def o1portsArc {E' : ExtMetric (Space d)} {x y : Space d} (γ : Path (E'.pt x) (E'.pt y))
    (hinj : Function.Injective γ) (hfin : pathLength γ ≠ ∞) : S16JoiningArc E' where
  curve := E'.val ∘ γ.extend
  isCurve := ⟨zero_le_one, γ.continuous_extend.continuousOn⟩
  injective := by
    intro s hs t ht hst
    have h : γ.extend s = γ.extend t := hst
    rw [Path.extend_apply γ hs, Path.extend_apply γ ht] at h
    exact congrArg Subtype.val (hinj h)
  finite := hfin

theorem o1portsArc_curve_zero {E' : ExtMetric (Space d)} {x y : Space d} (γ : Path (E'.pt x) (E'.pt y))
    (hinj : Function.Injective γ) (hfin : pathLength γ ≠ ∞) : (o1portsArc γ hinj hfin).curve 0 = x := by
  change E'.val (γ.extend 0) = x
  rw [Path.extend_zero]
  rfl

theorem o1portsArc_curve_one {E' : ExtMetric (Space d)} {x y : Space d} (γ : Path (E'.pt x) (E'.pt y))
    (hinj : Function.Injective γ) (hfin : pathLength γ ≠ ∞) : (o1portsArc γ hinj hfin).curve 1 = y := by
  change E'.val (γ.extend 1) = y
  rw [Path.extend_one]
  rfl

theorem o1portsArc_len {E' : ExtMetric (Space d)} {x y : Space d} (γ : Path (E'.pt x) (E'.pt y))
    (hinj : Function.Injective γ) (hfin : pathLength γ ≠ ∞) :
    E'.len (o1portsArc γ hinj hfin).curve 0 1 = pathLength γ := rfl

theorem o1portsArc_carrier {E' : ExtMetric (Space d)} {x y : Space d} (γ : Path (E'.pt x) (E'.pt y))
    (hinj : Function.Injective γ) (hfin : pathLength γ ≠ ∞) {T : Set (Space d)}
    (hT : ∀ t, E'.val (γ t) ∈ T) : (o1portsArc γ hinj hfin).carrier ⊆ T := by
  rintro _ ⟨t, ht, rfl⟩
  change E'.val (γ.extend t) ∈ T
  rw [Path.extend_apply γ ht]
  exact hT _

/-- **A pre-menu gives a port menu with the same number of arcs.** The layer depth `s` is chosen after the ports:
`s = min (1/8) ((2 − M)/2)`, where `M < 2` is the largest unit radius of a port. -/
theorem o1ports_menu_of_pre {E' : ExtMetric (Space d)} {w : Space d} {r tol : ℝ}
    {eX : Set (Space d × Space d)} {ι : Type} [Fintype ι] [Nonempty ι]
    (P : O1PortPre E' w r tol eX ι) :
    ∃ M : O1PortMenu E' w r tol eX, M.n = Fintype.card ι := by
  classical
  -- unit coordinates of the ports
  have hu : ∀ i, ∃ u : Space d, u ∈ o1pShell (7 / 4) 2 ∧ t18o1Pt w r u = ratPt (P.p i) := fun i => P.hp i
  choose u hush hueq using hu
  set Mx : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => cubicalRadius (u i)) with hMx
  have hMx2 : Mx < 2 := by
    rw [hMx, Finset.sup'_lt_iff]
    exact fun i _ => (hush i).2
  have hle : ∀ i, cubicalRadius (u i) ≤ Mx := fun i =>
    Finset.le_sup' (fun i => cubicalRadius (u i)) (Finset.mem_univ i)
  set s : ℝ := min (1 / 8) ((2 - Mx) / 2) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by linarith)
  have hs1 : s < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hs2 : s ≤ (2 - Mx) / 2 := min_le_right _ _
  have hs2' : s < 2 := by linarith
  let e := Fintype.equivFin ι
  have hfin : ∀ i, pathLength (P.pend i) ≠ ∞ := fun i =>
    ne_of_lt ((P.hlen i).trans_lt ENNReal.ofReal_lt_top)
  let Fa : Fin (Fintype.card ι) → S16JoiningArc E' := fun k =>
    o1portsArc (P.pend (e.symm k)) (P.hinj _) (hfin _)
  have hcar : ∀ k, (Fa k).carrier ⊆ P.G (e.symm k) := fun k =>
    o1portsArc_carrier _ _ _ (P.hrange _)
  have hext : (E'.pt '' (t18o1Pt w r '' o1portsExt)) ⊆
      E'.pt '' (t18o1Pt w r '' o1pShell (2 - s) 5) := by
    refine image_mono (image_mono ?_)
    intro v hv
    exact ⟨by linarith [hv.1], hv.2⟩
  refine ⟨{
    n := Fintype.card ι
    hn := Fintype.card_pos
    s := s
    hs := ⟨hs0, hs1⟩
    Fa := Fa
    p := fun k => P.p (e.symm k)
    hp := fun k => o1portsArc_curve_one _ _ _
    hport := fun k => ⟨u (e.symm k), ⟨(hush _).1, by linarith [hle (e.symm k)]⟩, hueq _⟩
    hFF := fun k l hkl => (P.hGdisj (fun h => hkl (e.symm.injective h))).mono (hcar k) (hcar l)
    hcollar := fun k => (hcar k).trans (P.hGcol _)
    hlen := fun k => by
      rw [o1portsArc_len]
      exact P.hlen _
    hcover := fun xy hxy => ?_ }, rfl⟩
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := P.hcover xy hxy
  refine ⟨⟨e i, ?_⟩, ⟨e j, ?_⟩⟩
  · have h0 : (Fa (e i)).curve 0 = P.q (e.symm (e i)) := o1portsArc_curve_zero _ _ _
    rw [h0, Equiv.symm_apply_apply]
    exact (internalEDist_anti hext _ _).trans_lt hi
  · have h0 : (Fa (e j)).curve 0 = P.q (e.symm (e j)) := o1portsArc_curve_zero _ _ _
    rw [h0, Equiv.symm_apply_apply]
    exact (internalEDist_anti hext _ _).trans_lt hj


/-! ## The cover step: one representative per successful menu annulus -/

/-- The closed inner hole of a clipped annulus (S17's `FiniteAnnularGateChart.hole`). -/
def o1portsHole (g : S16ClippedAnnulusGeometry d) : Set (Space d) := {z | g.radial z ≤ g.innerRadius}

/-- The open outer cube of a clipped annulus (S17's `FiniteAnnularGateChart.outer`). -/
def o1portsOuter (g : S16ClippedAnnulusGeometry d) : Set (Space d) := {z | g.radial z < g.outerRadius}

/-- The one-annulus gate chart at an anchor in the open hole. -/
def o1portsChart (g : S16ClippedAnnulusGeometry d) {x : Space d} (hx : g.radial x < g.innerRadius) :
    S17.FiniteAnnularGateChart d univ x 1 where
  geometry := fun _ => g
  anchor_inside := fun _ => hx
  working_subset_U := fun _ => subset_univ _
  pairwise_disjoint_working := fun i j hij => (hij (Subsingleton.elim i j)).elim

/-- **One successful clipped annulus joins two contacts in its hole** inside the constraint `F`, at cost
`< tol/4`, from their short initial arm segments (S17's `contact_cost_of_finite_chart` with one annulus). -/
theorem o1ports_chart_cost (E' : ExtMetric (Space d)) (F : Set (Space d)) (g : S16ClippedAnnulusGeometry d)
    {C0 δ tol : ℝ} (hC0 : 0 ≤ C0) (hδ : 0 ≤ δ) (hres : 2 * δ + C0 * (δ + δ) < tol / 4)
    (hsucc : S15.AllArmAnnulus E' (o1portsHole g) (o1portsOuter g) g.working F C0)
    {x x' : Space d} (hx : g.radial x < g.innerRadius) (hx' : g.radial x' < g.innerRadius)
    (R P : ℝ → Space d)
    (hR : E'.IsCurve R 0 1) (hRe : ContinuousOn R (Icc 0 1)) (hR0 : R 0 = x)
    (hRF : MapsTo R (Icc 0 1) F) (hRout : g.outerRadius ≤ g.radial (R 1))
    (hRlen : E'.len R 0 1 ≤ ENNReal.ofReal δ)
    (hP : E'.IsCurve P 0 1) (hPe : ContinuousOn P (Icc 0 1)) (hP0 : P 0 = x')
    (hPF : MapsTo P (Icc 0 1) F) (hPout : g.outerRadius ≤ g.radial (P 1))
    (hPlen : E'.len P 0 1 ≤ ENNReal.ofReal δ) :
    ∃ γ : Path (E'.pt x) (E'.pt x'), (∀ t, γ t ∈ E'.pt '' F) ∧
      pathLength γ < ENNReal.ofReal (tol / 4) := by
  obtain ⟨γ, hγin, hγlen⟩ := S17.contact_cost_of_finite_chart E' (o1portsChart g hx) one_pos hC0 hδ hδ hδ
    (fun _ => hsucc) R P hR hRe hP hPe hR0 (fun t ht => ⟨hRF ht, trivial⟩)
    (fun t ht => ⟨hPF ht, trivial⟩) hRlen hRlen hPlen
    (fun _ => show ¬ (g.radial (R 1) < g.outerRadius) from not_lt.mpr hRout)
    (fun _ => show g.radial (P 0) ≤ g.innerRadius by rw [hP0]; exact hx'.le)
    (fun _ => show ¬ (g.radial (P 1) < g.outerRadius) from not_lt.mpr hPout)
    (fun _ u hu _ => (curveLength_mono (E'.pt ∘ P) le_rfl hu.2).trans hPlen)
    (by rw [Nat.cast_one, div_one]; exact hres)
  refine ⟨γ.cast rfl (congrArg E'.pt hP0.symm), fun t => ?_, ?_⟩
  · obtain ⟨y, hy, hyeq⟩ := hγin t
    exact ⟨y, hy.1, hyeq⟩
  · change pathLength γ < _
    exact hγlen

/-- The contact points (both components) of a contact set. -/
def o1portsPts (eX : Set (Space d × Space d)) : Set (Space d) := {x | ∃ xy ∈ eX, x = xy.1 ∨ x = xy.2}

/-- **The chart data** for the contact points `S` at the placement `(w, r)`, tolerance `tol`, for a finite
clipped-annulus menu `ann` with a prescribed **success set** `good` and constants `C0, δ`:
* `succ` — every successful annulus has the clipped all-arm connector (`S15.AllArmAnnulus`) with constraint the
  closed exterior part `2 ≤ |u| < 5` of the access collar (Lemma 12.14's clipped success, 2520–2546);
* `dens` — every contact lies in the open hole of a successful menu annulus (annular density, 4144);
* `arm` — from a contact in the hole of a successful annulus, a closed-exterior `E'`-curve leaving its outer cube
  of length `≤ δ` (the initial segment of its arm: Def. 13.20's occupation bound with (13.14), 3723–3727);
* `pend` — every contact has a pendant in every open neighbourhood (Lemma 13.16);
* `spare` — some pendant exists (used only when there is no contact). -/
structure O1ChartData (E' : ExtMetric (Space d)) (w : Space d) (r tol : ℝ) (S : Set (Space d)) {m : ℕ}
    (ann : Fin m → S16ClippedAnnulusGeometry d) (good : Set (Fin m)) (C0 δ : ℝ) : Prop where
  succ : ∀ l ∈ good, S15.AllArmAnnulus E' (o1portsHole (ann l)) (o1portsOuter (ann l)) (ann l).working
    (t18o1Pt w r '' o1portsExt) C0
  dens : ∀ x ∈ S, ∃ l ∈ good, (ann l).radial x < (ann l).innerRadius
  arm : ∀ x ∈ S, ∀ l ∈ good, (ann l).radial x < (ann l).innerRadius →
    ∃ P : ℝ → Space d, E'.IsCurve P 0 1 ∧ ContinuousOn P (Icc 0 1) ∧ P 0 = x ∧
      MapsTo P (Icc 0 1) (t18o1Pt w r '' o1portsExt) ∧
      (ann l).outerRadius ≤ (ann l).radial (P 1) ∧ E'.len P 0 1 ≤ ENNReal.ofReal δ
  pend : ∀ x ∈ S, ∀ G : Set (Space d), IsOpen G → x ∈ G → O1PendantAt E' w r tol x G
  spare : ∃ x, O1PendantAt E' w r tol x univ

/-- **The cover step (Lemma 13.23 with the deterministic representative bound).** Chart data for a menu of `m`
annuli give a pre-menu with at most `max m 1` arcs. -/
theorem o1ports_pre_of_charts {E' : ExtMetric (Space d)} {w : Space d} {r tol : ℝ}
    {eX : Set (Space d × Space d)} {m : ℕ} {ann : Fin m → S16ClippedAnnulusGeometry d}
    {good : Set (Fin m)} {C0 δ : ℝ} (hC0 : 0 ≤ C0) (hδ : 0 ≤ δ)
    (hres : 2 * δ + C0 * (δ + δ) < tol / 4)
    (H : O1ChartData E' w r tol (o1portsPts eX) ann good C0 δ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι), Fintype.card ι ≤ max m 1 ∧
      Nonempty (O1PortPre E' w r tol eX ι) := by
  classical
  set F : Set (Space d) := t18o1Pt w r '' o1portsExt with hF
  set S : Set (Space d) := o1portsPts eX with hS
  have hmemS : ∀ xy ∈ eX, xy.1 ∈ S ∧ xy.2 ∈ S := fun xy hxy =>
    ⟨⟨xy, hxy, Or.inl rfl⟩, ⟨xy, hxy, Or.inr rfl⟩⟩
  -- the menu annuli holding a contact, and one contact in each
  let occ : Fin m → Prop := fun l => ∃ x ∈ S, (ann l).radial x < (ann l).innerRadius
  let L : Finset (Fin m) := Finset.univ.filter (fun l => l ∈ good ∧ occ l)
  let xrep : Fin m → Space d := fun l => if h : occ l then h.choose else 0
  have hxrep : ∀ l, occ l → xrep l ∈ S ∧ (ann l).radial (xrep l) < (ann l).innerRadius := by
    intro l hl
    simp only [xrep, hl, ↓reduceDIte]
    exact hl.choose_spec
  let reps : Finset (Space d) := L.image xrep
  have hcard : reps.card ≤ m :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  have hrepS : ∀ x ∈ reps, x ∈ S := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
    exact (hxrep l (Finset.mem_filter.mp hl).2.2).1
  -- every contact point is in the hole of a successful annulus whose representative is in `reps`
  have hrepOf : ∀ x' ∈ S, ∃ l ∈ good, (ann l).radial x' < (ann l).innerRadius ∧ xrep l ∈ reps ∧
      (ann l).radial (xrep l) < (ann l).innerRadius ∧ xrep l ∈ S := by
    intro x' hx'
    obtain ⟨l, hl, hx'l⟩ := H.dens x' hx'
    have hocc : occ l := ⟨x', hx', hx'l⟩
    exact ⟨l, hl, hx'l, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hocc⟩),
      (hxrep l hocc).2, (hxrep l hocc).1⟩
  by_cases hne : reps.Nonempty
  · -- disjoint neighbourhoods of the distinct representatives
    obtain ⟨Ug, hUg, hUgdisj⟩ := (reps.finite_toSet).t2_separation
    have hpendx : ∀ x : reps, O1PendantAt E' w r tol x.1 (Ug x.1) := fun x =>
      H.pend x.1 (hrepS x.1 x.2) (Ug x.1) (hUg x.1).2 (hUg x.1).1
    choose q p pend hp hinj hrange hlen acc hacc hacclen using hpendx
    have hcov : ∀ x' ∈ S, ∃ i : reps, internalEDist (E'.pt '' F) (E'.pt x') (E'.pt (q i)) <
        ENNReal.ofReal tol := by
      intro x' hx'
      obtain ⟨l, hl, hx'l, hrm, hrl, hrS⟩ := hrepOf x' hx'
      obtain ⟨R, hR, hRe, hR0, hRF, hRout, hRlen⟩ := H.arm _ hrS l hl hrl
      obtain ⟨P, hP, hPe, hP0, hPF, hPout, hPlen⟩ := H.arm x' hx' l hl hx'l
      obtain ⟨γ, hγin, hγlen⟩ := o1ports_chart_cost E' F (ann l) hC0 hδ hres (H.succ l hl) hrl hx'l
        R P hR hRe hR0 hRF hRout hRlen hP hPe hP0 hPF hPout hPlen
      let i : reps := ⟨xrep l, hrm⟩
      refine ⟨i, ?_⟩
      let γ' : Path (E'.pt x') (E'.pt (q i)) := γ.symm.trans (acc i)
      have hγ'in : ∀ s, γ' s ∈ E'.pt '' F := by
        intro s
        have hz : γ' s ∈ range γ' := mem_range_self _
        simp only [γ'] at hz
        rw [Path.trans_range, Path.symm_range] at hz
        rcases hz with ⟨u, hu⟩ | ⟨u, hu⟩
        · rw [← hu]
          exact hγin u
        · rw [← hu]
          exact ⟨E'.val (acc i u), hacc i u, rfl⟩
      calc internalEDist (E'.pt '' F) (E'.pt x') (E'.pt (q i)) ≤ pathLength γ' :=
            internalEDist_le_pathLength γ' hγ'in
        _ = pathLength γ + pathLength (acc i) := by
            simp only [γ', pathLength_trans, pathLength_symm]
        _ < ENNReal.ofReal (tol / 4) + ENNReal.ofReal (tol / 2) :=
            ENNReal.add_lt_add hγlen (hacclen i)
        _ ≤ ENNReal.ofReal tol := by
            have htol : 0 < tol := by nlinarith
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
    have : Nonempty reps := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    refine ⟨reps, inferInstance, inferInstance, ?_, ⟨{
      G := fun x => Ug x.1 ∩ t18o1Pt w r '' o1pShell (7 / 4) 5
      hGdisj := fun x y hxy =>
        (hUgdisj x.2 y.2 (fun h => hxy (Subtype.ext h))).mono inter_subset_left inter_subset_left
      hGcol := fun x => inter_subset_right
      q := q
      p := p
      hp := hp
      pend := pend
      hinj := hinj
      hrange := hrange
      hlen := hlen
      hcover := fun xy hxy => ⟨hcov xy.1 (hmemS xy hxy).1, hcov xy.2 (hmemS xy hxy).2⟩ }⟩⟩
    rw [Fintype.card_coe]
    exact hcard.trans (le_max_left _ _)
  · -- no representative, hence no contact: one spare pendant
    have hS0 : ∀ x' ∈ S, False := by
      intro x' hx'
      obtain ⟨l, -, -, hrm, -⟩ := hrepOf x' hx'
      exact hne ⟨_, hrm⟩
    obtain ⟨x0, q0, p0, pend0, hp0, hinj0, hrange0, hlen0, -⟩ := H.spare
    refine ⟨Unit, inferInstance, inferInstance, by simp, ⟨{
      G := fun _ => t18o1Pt w r '' o1pShell (7 / 4) 5
      hGdisj := fun i j hij => (hij (Subsingleton.elim i j)).elim
      hGcol := fun _ => subset_rfl
      q := fun _ => q0
      p := fun _ => p0
      hp := fun _ => hp0
      pend := fun _ => pend0
      hinj := fun _ => hinj0
      hrange := fun _ t => (hrange0 t).2
      hlen := fun _ => hlen0
      hcover := fun xy hxy => ((hS0 _ (hmemS xy hxy).1).elim) }⟩⟩

/-- **The deterministic cover step, port-menu form**: chart data for a menu of `m` annuli (any metric `E'`, any
success set) give an `O1PortMenu` with at most `max m 1` arcs. -/
theorem o1ports_menu_of_charts {E' : ExtMetric (Space d)} {w : Space d} {r tol : ℝ}
    {eX : Set (Space d × Space d)} {m : ℕ} {ann : Fin m → S16ClippedAnnulusGeometry d}
    {good : Set (Fin m)} {C0 δ : ℝ} (hC0 : 0 ≤ C0) (hδ : 0 ≤ δ)
    (hres : 2 * δ + C0 * (δ + δ) < tol / 4)
    (H : O1ChartData E' w r tol (o1portsPts eX) ann good C0 δ) :
    ∃ M : O1PortMenu E' w r tol eX, M.n ≤ max m 1 := by
  obtain ⟨ι, _, _, hcard, ⟨P⟩⟩ := o1ports_pre_of_charts hC0 hδ hres H
  obtain ⟨M, hM⟩ := o1ports_menu_of_pre P
  exact ⟨M, hM ▸ hcard⟩

end Pre

end PositiveQMetric

#print axioms PositiveQMetric.o1ports_menu_of_pre
#print axioms PositiveQMetric.o1ports_chart_cost
#print axioms PositiveQMetric.o1ports_pre_of_charts
#print axioms PositiveQMetric.o1ports_menu_of_charts
