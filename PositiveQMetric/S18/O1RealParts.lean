import PositiveQMetric.S18.O1RealData

/-!
# O1-Geo, round 5: the per-realization construction split into the paper's three lemmas

`O1RealDataProbInputAll` (`S18/O1RealData.lean`) asks, on marks ∩ scale and outside failure `η'`, for a bounded
template and O1-Geo's construction data at its placement. This file splits it into the paper's three steps, each a
named Prop, and **proves the reduction** `o1parts_reduce`.

The geometry is in the unit coordinates of the placed label (centre `w = z + v (j+σ)`, unit `r = 64^{j+σ}`,
`t18o1Pt w r u = w + r•u`), with cubical radius `|u|`:
* collector sphere `|u| = 2` (`ρc = 2`), outer sphere `|u| = 4`, collar `2 ≤ |u| ≤ 4` (the canonical arm datum
  `o1pCanon`, whose eligible contacts are `o1pContacts`);
* data annulus `1 < |u| < 2` (the profile's support annulus of `O1BoxGeomC7`);
* **access collar** `7/4 < |u| < 5`: the pendant access arcs lie in it, and the trial boxes of (i) lie below it. This
  is the paper's "the whole access collar lies compactly in U" (3567), with a fixed depth;
* access layer `2 − s < |u| < 5`, of a depth `s < 1/4` chosen by the menu.

The three pieces:
* **(ii) `O1PortsInputAll` — Lemma 13.23's port menu** (4145–4148), in probability. For every intrinsic access
  tolerance `t·c(r)` and failure `η'` there is a bound `N`. Outside failure `η'`, at every placement, there is a menu
  (`O1PortMenu`) of at most `N` disjoint pendant arcs in the access collar, each of `E`-length `≤ t·c(r)`, ending at
  rational ports `pᵢ` with `7/4 < |pᵢ| < 2 − s`. Every eligible contact is within internal `E`-distance
  `< t·c(r)` of an arc's root, inside the access layer. Uniform in the placement, as the paper's
  "deterministic bound on the number of contact representatives" (4146–4147) is.
* **(i) `O1FrameInputAll` — S16's frame through the marks, with Lemma 13.12's charts** (Lemma 13.17, Prop. 13.19's
  frame, 3560–3600; the amplification, 4129–4140). For every failure `η'` and port bound `N` there is a geometry
  (boxes, ratio, `σR`), chosen after `N` as the paper chooses the trial count after the representative bound.
  Outside failure `η'` on marks ∩ scale, for every menu with at most `N` arcs and every stub budget `κ > 0`, there is
  a frame bundle (`O1FrameBundle`). It contains:
  - a region `Wr` between the data annulus and the access layer, holding the ports;
  - S16's signed frame in `Wr`, carrying the conclusions of `s16_exists_signed_frame` for the menu's arcs, with
    `cprime < c₁`;
  - Lemma 13.12's charts at every contact threshold and cutoff.
* **(iii) `O1AssemblyInputAll` — Prop. 13.19's profile, reserves and template, and Cor. 13.9's comparability**
  (3600–3685, 4150–4158). There is a tolerance `t > 0` (fixed by the comparability constants and `K₀`) such that,
  almost surely at every placement, every menu at tolerance `t·c(r)` has a stub budget `κ > 0`. With it, every
  frame bundle for that menu gives the construction data (`o1realDataSet`): a `Λ`-bounded K₀-admissible template, the
  profile with weight bounds, the strict reserves (strict cutoff, carrier inside `{q < ρ} ∪ holes`), the network,
  and the insertion routes through the menu (S17's `insertionRoutes_uniform_of_menu` pattern).

**Order of choices** (the paper's, 4136–4158): `t` from (iii), then `N` from (ii) at `(t, η'/2)`, then the geometry
from (i) at `(η'/2, N)`. (iii) is almost sure, so the failures add to `η'` (`o1parts_reduce`).

**Faithfulness notes.**
* **(i) must produce globally protected marks.** The marks event `o1pMarks` (`T18D1R4DistRW`) gives, in each box,
  a witness with `ρ b₂ · E_int < D_int` only for the distances *internal to a small capped constraint*. S16's frame,
  hence `O1GeoFrame` and the construction data, uses (13.13)'s *global* `D(u_R, v_R) > a_R` (3606; Lean:
  `s16_exists_signed_frame`'s `hend`, and the frame's cut lower tests through `internal_lower_of_dist_lower`). The
  paper bridges this with the witness's exit tests (4095–4096: "the local endpoint and exit tests imply a strict
  global rational endpoint lower bound"; 4108–4112), which the Lean marks event does not record. So (i)'s prover must
  produce marks with exit tests (the amplification of 4129–4140 at Lemma 13.30's witnesses). The marks event only
  shrinks the bad set. (i) is true by the paper, but it is more than "the frame through the given marks".
* (ii) is unconditional (not restricted to marks ∩ scale), because the menu does not depend on the geometry, which is
  chosen later. The paper's event is the high-probability inverse-modulus ∩ annular event (B1, B3; `o1ann_lab_tail`).
* The fixed collar depth `1/4` and the canonical arm datum are choices of the split. (iii) must use the canonical
  collar, ends and regions (`O1BoxGeomC7` allows them), and a support annulus inside `Wr`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

section Parts

variable {d : ℕ}

/-! ## §1. Unit regions and the canonical arm datum -/

/-- The open cubical shell `lo < |u| < hi` in unit coordinates. -/
def o1pShell (lo hi : ℝ) : Set (Space d) := {u | lo < cubicalRadius u ∧ cubicalRadius u < hi}

/-- **The canonical template** for the arm datum: the collar `2 ≤ |u| ≤ 4`, ends the spheres `|u| = 2` and `|u| = 4`,
data annulus `1 < |u| < 2`, insertion region `1/2 < |u| < 5`, band `a_f < |u| < b_f`. Only its collar, ends and
constants enter the eligible set. -/
def o1pCanon (K₀ : T18C7Consts) : T18O1Template d where
  f := 0
  B := o1pShell K₀.a_f K₀.b_f
  W := o1pShell 1 2
  U := o1pShell 1 2
  Bt := o1pShell K₀.a_f K₀.b_f
  Ui := o1pShell (1 / 2) 5
  buffers := fun _ => ∅
  other := fun _ _ => {u | K₀.wm < cubicalRadius u}
  K := {u | 2 ≤ cubicalRadius u ∧ cubicalRadius u ≤ 4}
  A0 := {u | cubicalRadius u = 2}
  A1 := {u | cubicalRadius u = 4}

/-- **The eligible contacts** at the placement `(w, r)` for the canonical arm datum: the pairs `(P 0, Q 1)` of
eligible arm pairs (`t18pdc3bEligible`, C7's class at `K₀`'s constants). -/
def o1pContacts (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (w : Space p.d) (r : ℝ) (h : Distribution p.d) : Set (Space p.d × Space p.d) :=
  {xy | ∃ PQ, (h, PQ) ∈ t18pdc3bEligible D r w (o1boxPlaceC7 p.ξ.1 c c₁ K₀ (o1pCanon K₀) w r) ∧
    xy = (PQ.1.1 0, PQ.2.1 1)}

/-! ## §2. The interfaces -/

/-- **(ii)'s output: Lemma 13.23's port menu** at the placement `(w, r)`, for the metric `E'`, at tolerance `tol`,
covering the contact set `eX`. It has `n ≥ 1` disjoint pendant joining arcs `Fa i` in the access collar
`7/4 < |u| < 5`, of `E'`-length `≤ tol`, each ending at a rational port `pᵢ` with `7/4 < |pᵢ| < 2 − s`.
Every contact is within internal `E'`-distance `< tol` of an arc's root `Fa i 0`, inside the access layer
`2 − s < |u| < 5`. -/
structure O1PortMenu (E' : ExtMetric (Space d)) (w : Space d) (r tol : ℝ)
    (eX : Set (Space d × Space d)) where
  n : ℕ
  hn : 0 < n
  s : ℝ
  hs : 0 < s ∧ s < 1 / 4
  Fa : Fin n → S16JoiningArc E'
  p : Fin n → Fin d → ℚ
  hp : ∀ i, (Fa i).curve 1 = ratPt (p i)
  hport : ∀ i, ratPt (p i) ∈ t18o1Pt w r '' o1pShell (7 / 4) (2 - s)
  hFF : Pairwise fun i j => Disjoint (Fa i).carrier (Fa j).carrier
  hcollar : ∀ i, (Fa i).carrier ⊆ t18o1Pt w r '' o1pShell (7 / 4) 5
  hlen : ∀ i, E'.len (Fa i).curve 0 1 ≤ ENNReal.ofReal tol
  hcover : ∀ xy ∈ eX,
    (∃ i, internalEDist (E'.pt '' (t18o1Pt w r '' o1pShell (2 - s) 5)) (E'.pt xy.1)
      (E'.pt ((Fa i).curve 0)) < ENNReal.ofReal tol) ∧
    (∃ i, internalEDist (E'.pt '' (t18o1Pt w r '' o1pShell (2 - s) 5)) (E'.pt xy.2)
      (E'.pt ((Fa i).curve 0)) < ENNReal.ofReal tol)

/-- **(i)'s output: S16's signed frame through the marks for a menu, with Lemma 13.12's charts.** It consists of:
* a region `Wr` (open, between the data annulus and the access layer, holding the ports);
* the conclusions of `s16_exists_signed_frame` for the menu's arcs at stub budget `κ`, with `cprime < c₁`;
* the charts at every contact threshold and cutoff. -/
structure O1FrameBundle {D' E' : ExtMetric (Space d)} {w : Space d} {r tol : ℝ}
    {eX : Set (Space d × Space d)} (M : O1PortMenu E' w r tol eX) (c₁ κ : ℝ) where
  Wr : Set (Space d)
  hWo : IsOpen Wr
  hWsub : Wr ⊆ t18o1Pt w r '' o1pShell 1 (2 - M.s)
  aWall : ℝ
  cprime : ℝ
  a' : Fin M.n → ℝ
  Fr : O1GeoFrame D' E' Wr Wr aWall a'
  hcp : 0 < cprime ∧ cprime < c₁
  haWall : 0 < aWall
  ha' : ∀ i, 0 < a' i ∧ Fr.cutLen i < cprime * a' i
  hstub : (∑ i, Fr.stubLen i) < κ
  hT : Fr.T ⊆ Wr
  hTc : IsCompact Fr.T
  hLc : IsCompact {y | Fr.q y ≤ Fr.r₃}
  hLW : {y | Fr.q y ≤ Fr.r₃} ⊆ Wr
  hLF : Disjoint {y | Fr.q y ≤ Fr.r₃} (⋃ i, (M.Fa i).carrier)
  hpT : ∀ i, ratPt (M.p i) ∈ Fr.T
  charts : ∀ δ₀ Tch : ℝ, 0 < δ₀ → 0 ≤ Tch → Nonempty (O1GeoCharts Fr δ₀ Tch)

end Parts

/-! ## §3. The three named Props -/

/-- The menu event at the placement `(w, r)`: a port menu for the recentred `E` at tolerance `t·c(r)`, covering the
eligible contacts, with at most `N` arcs. -/
def o1pMenuSet (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts) (t : ℝ) (N : ℕ)
    (w : Space p.d) (r : ℝ) : Set (Distribution p.d) :=
  {h | ∃ M : O1PortMenu (E (t18wlRec r w h)).toExtMetric w r (t * c r) (o1pContacts p D c c₁ K₀ w r h),
    M.n ≤ N}

/-- The frame event at the placement `(w, r)`: every menu (any tolerance) with at most `N` arcs has a frame bundle
at every stub budget. -/
def o1pFrameSet (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts) (N : ℕ)
    (w : Space p.d) (r : ℝ) : Set (Distribution p.d) :=
  {h | ∀ (tol : ℝ)
      (M : O1PortMenu (E (t18wlRec r w h)).toExtMetric w r tol (o1pContacts p D c c₁ K₀ w r h)),
    M.n ≤ N → ∀ κ : ℝ, 0 < κ →
      Nonempty (O1FrameBundle (D' := (D (t18wlRec r w h)).toExtMetric) M c₁ κ)}

/-- The assembly event at the label `(z, j)` with shift `v` and level shift `σ`: every menu at tolerance `t·c(r)`
has a stub budget `κ > 0` with which every frame bundle gives the construction data. -/
def o1pAssemblySet (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts) (t : ℝ)
    (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) : Set (Distribution p.d) :=
  {h | ∀ M : O1PortMenu (E (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h)).toExtMetric
        (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)) (t * c ((64 : ℝ) ^ (j + σ)))
        (o1pContacts p D c c₁ K₀ (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)) h),
    ∃ κ : ℝ, 0 < κ ∧
      ∀ _B : O1FrameBundle (D' := (D (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h)).toExtMetric)
        M c₁ κ, h ∈ o1realDataSet p D E c c₁ K₀ v σ j z}

/-- **(ii) — Lemma 13.23's port menu, in probability, uniform in the placement**: for every tolerance `t > 0` and
failure `η' > 0` there is a port bound `N` such that, for every shift, level shift, capped level and centre, the
menu event fails with probability at most `η'`. -/
def O1PortsInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ t : ℝ, 0 < t → ∀ η' : ℝ, 0 < η' → ∃ N : ℕ,
      ∀ (v : ℤ → Space p.d) (σ : ℤ), ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p (o1pMenuSet p D E c c₁ K₀ t N (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ ≤
          ENNReal.ofReal η'

/-- **(i) — S16's frame through the marks, with Lemma 13.12's charts, in probability**: for every failure `η' > 0`
and port bound `N` there is a geometry (chosen after `N`) such that, on marks ∩ scale at every `σ ≥ σR`, `β > 0`,
capped level and centre, the frame event fails with probability at most `η'`. -/
def O1FrameInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η' : ℝ, 0 < η' → ∀ N : ℕ, ∃ G : O1SlackGeom p.d K₀,
      ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
        ∀ z : Space p.d,
          i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩
            (o1pFrameSet p D E c c₁ K₀ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ) ≤
            ENNReal.ofReal η'

/-- **(iii) — Prop. 13.19's profile, reserves and template, with Cor. 13.9's comparability, almost surely**: a
tolerance `t > 0` such that, at every shift, level shift, level and centre, the assembly event holds almost
surely. -/
def O1AssemblyInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (_ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∃ t : ℝ, 0 < t ∧ ∀ (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d),
      ∀ᵐ h ∂(i11Law p), h ∈ o1pAssemblySet p D E c c₁ K₀ t v σ j z

/-! ## §4. The reduction -/

/-- On the menu, frame and assembly events, the construction data exist. -/
theorem o1parts_data_of_mem {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ : ℝ} {K₀ : T18C7Consts}
    {t : ℝ} {N : ℕ} {v : ℤ → Space p.d} {σ j : ℤ} {z : Space p.d} {h : Distribution p.d}
    (hM : h ∈ o1pMenuSet p D E c c₁ K₀ t N (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))
    (hF : h ∈ o1pFrameSet p D E c c₁ K₀ N (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))
    (hA : h ∈ o1pAssemblySet p D E c c₁ K₀ t v σ j z) :
    h ∈ o1realDataSet p D E c c₁ K₀ v σ j z := by
  obtain ⟨M, hMN⟩ := hM
  obtain ⟨κ, hκ, hall⟩ := hA M
  obtain ⟨B⟩ := hF _ M hMN κ hκ
  exact hall B

/-- **The reduction: (ii), (i) and (iii) give `O1RealDataProbInputAll`.** Choose `t` by (iii), `N` by (ii) at
`(t, η'/2)`, the geometry by (i) at `(η'/2, N)`, and add the failures. -/
theorem o1parts_reduce (p : Parameters) (Hii : O1PortsInputAll p) (Hi : O1FrameInputAll p)
    (Hiii : O1AssemblyInputAll p) : O1RealDataProbInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' hη'
  obtain ⟨t, ht, HA⟩ := Hiii hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀
  obtain ⟨N, HM⟩ := Hii hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ t ht (η' / 2)
    (by positivity)
  obtain ⟨G, HF⟩ := Hi hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ (η' / 2)
    (by positivity) N
  refine ⟨G, fun σ hσ β hβ j hj z => ?_⟩
  have hnull : i11Law p (o1pAssemblySet p D E c c₁ K₀ t G.v σ j z)ᶜ = 0 :=
    ae_iff.mp (HA G.v σ j z)
  have hsub : o1slackEvent p D E c ARev b₂ G σ β z j ∩ (o1realDataSet p D E c c₁ K₀ G.v σ j z)ᶜ ⊆
      ((o1pMenuSet p D E c c₁ K₀ t N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ ∪
        (o1slackEvent p D E c ARev b₂ G σ β z j ∩
          (o1pFrameSet p D E c c₁ K₀ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ)) ∪
      (o1pAssemblySet p D E c c₁ K₀ t G.v σ j z)ᶜ := by
    rintro h ⟨hev, hnd⟩
    by_contra hcon
    simp only [mem_union, mem_compl_iff, mem_inter_iff, not_or, not_and, not_not] at hcon
    obtain ⟨⟨hM, hF⟩, hA⟩ := hcon
    exact hnd (o1parts_data_of_mem hM (hF hev) hA)
  calc i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩ (o1realDataSet p D E c c₁ K₀ G.v σ j z)ᶜ)
      ≤ i11Law p (((o1pMenuSet p D E c c₁ K₀ t N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ ∪
          (o1slackEvent p D E c ARev b₂ G σ β z j ∩
            (o1pFrameSet p D E c c₁ K₀ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ)) ∪
          (o1pAssemblySet p D E c c₁ K₀ t G.v σ j z)ᶜ) := measure_mono hsub
    _ ≤ i11Law p ((o1pMenuSet p D E c c₁ K₀ t N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ ∪
          (o1slackEvent p D E c ARev b₂ G σ β z j ∩
            (o1pFrameSet p D E c c₁ K₀ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ)) +
        i11Law p (o1pAssemblySet p D E c c₁ K₀ t G.v σ j z)ᶜ := measure_union_le _ _
    _ ≤ (ENNReal.ofReal (η' / 2) + ENNReal.ofReal (η' / 2)) + 0 := by
        rw [hnull]
        gcongr
        exact (measure_union_le _ _).trans
          (add_le_add (HM G.v σ j hj z) (HF σ hσ β hβ j hj z))
    _ = ENNReal.ofReal η' := by
        rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- **(ii), (i), (iii) and (b♭) give the field-4 target** (`o1real_target`). -/
theorem o1parts_target (p : Parameters) (Hii : O1PortsInputAll p) (Hi : O1FrameInputAll p)
    (Hiii : O1AssemblyInputAll p) (Hb : O1UniformProbInputAll p) :
    0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
      ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
      ∀ η : ℝ, 0 < η → O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ :=
  o1real_target p (o1parts_reduce p Hii Hi Hiii) Hb

end PositiveQMetric

#print axioms PositiveQMetric.o1parts_data_of_mem
#print axioms PositiveQMetric.o1parts_reduce
#print axioms PositiveQMetric.o1parts_target
