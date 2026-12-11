import PositiveQMetric.S18.O1RealParts

/-!
# The frame bundle with S16's protected star (repair of piece (iii), AUD-SPLIT4 §F, ruling Q73)

`O1FrameBundle` (`S18/O1RealParts.lean`) records the conclusions of `s16_exists_signed_frame` but not the shape of
the tree `T` that `s16_protected_star` builds (`S16/ProtectedStar.lean:252`): `T = Tc ∪ ⋃ leaf stubs`, `Tc` the
compact central remainder, `T` a finite topological tree, the stubs terminal (paper 3614). Under the repaired
convention every leaf stub lies in a buffer (weight `≥ 1`, `O1BoxConv`), while the discount tube carrying the cut
routes and the insertion's tree routes has weight `≤ λ₊`, which (13.19) forces below `1`. A bundle whose cut routes
all meet a stub is consistent with every field of `O1FrameBundle`, and no construction data use it (AUD-SPLIT4 §F).

`O1FrameBundleT` adds the star, in the form the construction consumes:
* the **central part** `Tc` (compact), with `T = Tc ∪ ⋃ stub i`, and `T` a finite topological tree;
* a compact **core** `Tcore ⊆ Tc` disjoint from every stub (the central remainder minus a short final piece of each
  bridge `e i`, so that the junction `e i (ς i)` is cut off), with
  - routes inside `Tcore` between any two of its points, of length `≤ LTc` (`S16CarrierRoutes`);
  - every cut route `xu R j → xv R k` inside `Tcore` (so inside `Tc` minus the stubs), of length `≤ cutLen R`
    (S16's cut routes run along the protected middles, which the stubs precede);
* for each leaf `i`: the port `p i` lies on stub `i`, and an **attachment** point `att i ∈ Tcore` is reached from it by
  a route inside `T` of length `≤ attLen i`, with `0 ≤ attLen i` and `∑ attLen < κ` (along the stub, then the short final piece of
  `e i`; the stub budget is already `∑ stubLen < κ`);
* the general restoration **network** `Net`: compact, inside `Wr`, disjoint from `Tcore`, joining any two stub points
  by routes of length `≤ LTn` (`o1geo_exists_network`, codimension two, `d ≥ 3`, from S16's box and density inputs,
  which `O1FrameReg` already carries).
Pairwise disjointness of the stubs is automatic (`stub_gate`, `gateDisjoint`).

The corrected pieces and the reduction (all proved here):
* (i)T `O1FrameInputTAll`: (i) with `O1FrameBundleT`; `o1frameT_frame : (i)T → (i)`;
* (iii)T `O1AssemblyInputTAll`: (iii) with `O1FrameBundleT`; `o1frameT_assembly_of_plain : (iii) → (iii)T`;
* `o1frameT_reduce : (ii) → (i)T → (iii)T → O1RealDataProbInputAll` (the paper's order of choices, as
  `o1parts_reduce`), and `o1frameT_target` (with (b♭), the field-4 target).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

section Bundle

variable {d : ℕ}

/-- **The frame bundle with S16's protected star** (see the module doc). -/
structure O1FrameBundleT {D' E' : ExtMetric (Space d)} {w : Space d} {r tol : ℝ}
    {eX : Set (Space d × Space d)} (M : O1PortMenu E' w r tol eX) (c₁ κ : ℝ)
    extends O1FrameBundle (D' := D') M c₁ κ where
  /-- the central part (S16's central remainder) -/
  Tc : Set (Space d)
  Tc_compact : IsCompact Tc
  T_eq : Fr.T = Tc ∪ ⋃ i, Fr.stub i
  T_tree : Appendix.IsFiniteTopologicalTree ↥Fr.T
  /-- the core: the central part off the stubs -/
  Tcore : Set (Space d)
  Tcore_compact : IsCompact Tcore
  Tcore_Tc : Tcore ⊆ Tc
  Tcore_stub : ∀ i, Disjoint Tcore (Fr.stub i)
  LTc : ℝ
  coreRoutes : S16CarrierRoutes E' Tcore (ENNReal.ofReal LTc)
  cutCore : ∀ R j k, ∃ Q : Path (E'.pt (Fr.cut.xu R j)) (E'.pt (Fr.cut.xv R k)),
    (∀ s, E'.val (Q s) ∈ Tcore) ∧ pathLength Q ≤ ENNReal.ofReal (Fr.cutLen R)
  /-- the ports are on their stubs and reach the core cheaply -/
  port_stub : ∀ i, ratPt (M.p i) ∈ Fr.stub i
  att : Fin M.n → Space d
  att_core : ∀ i, att i ∈ Tcore
  attLen : Fin M.n → ℝ
  attLen_nonneg : ∀ i, 0 ≤ attLen i
  attRoute : ∀ i, ∃ P : Path (E'.pt (ratPt (M.p i))) (E'.pt (att i)),
    (∀ s, E'.val (P s) ∈ Fr.T) ∧ pathLength P ≤ ENNReal.ofReal (attLen i)
  attLen_sum : (∑ i, attLen i) < κ
  /-- the general restoration network -/
  Net : Set (Space d)
  Net_compact : IsCompact Net
  Net_Wr : Net ⊆ Wr
  Net_core : Disjoint Net Tcore
  LTn : ℝ
  netRoutes : ∀ i j, ∀ x ∈ Fr.stub i, ∀ y ∈ Fr.stub j, ∃ γ : Path (E'.pt x) (E'.pt y),
    (∀ s, E'.val (γ s) ∈ Net) ∧ pathLength γ ≤ ENNReal.ofReal LTn

end Bundle

/-! ## The corrected pieces (i)T and (iii)T -/

/-- The star-frame event: every menu with at most `N` arcs has, at every stub budget, a frame bundle with S16's
protected star. -/
def o1pFrameTSet (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts) (N : ℕ)
    (w : Space p.d) (r : ℝ) : Set (Distribution p.d) :=
  {h | ∀ (tol : ℝ)
      (M : O1PortMenu (E (t18wlRec r w h)).toExtMetric w r tol (o1pContacts p D c c₁ K₀ w r h)),
    M.n ≤ N → ∀ κ : ℝ, 0 < κ →
      Nonempty (O1FrameBundleT (D' := (D (t18wlRec r w h)).toExtMetric) M c₁ κ)}

/-- **(i)T**: `O1FrameInputAll` with `O1FrameBundleT`. -/
def O1FrameInputTAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η' : ℝ, 0 < η' → ∀ N : ℕ, ∃ G : O1SlackGeom p.d K₀,
      ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
        ∀ z : Space p.d,
          i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩
            (o1pFrameTSet p D E c c₁ K₀ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ) ≤
            ENNReal.ofReal η'

/-- The corrected assembly event: every menu at tolerance `t·c(r)` has a stub budget `κ > 0` with which every
frame bundle with S16's protected star gives the construction data. -/
def o1pAssemblyTSet (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts) (t : ℝ)
    (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) : Set (Distribution p.d) :=
  {h | ∀ M : O1PortMenu (E (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h)).toExtMetric
        (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)) (t * c ((64 : ℝ) ^ (j + σ)))
        (o1pContacts p D c c₁ K₀ (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)) h),
    ∃ κ : ℝ, 0 < κ ∧
      ∀ _B : O1FrameBundleT (D' := (D (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h)).toExtMetric)
        M c₁ κ, h ∈ o1realDataSet p D E c c₁ K₀ v σ j z}

/-- **(iii)T**: `O1AssemblyInputAll` with `O1FrameBundleT`. -/
def O1AssemblyInputTAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (_ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∃ t : ℝ, 0 < t ∧ ∀ (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d),
      ∀ᵐ h ∂(i11Law p), h ∈ o1pAssemblyTSet p D E c c₁ K₀ t v σ j z

/-- (i)T gives (i): forget the star. -/
theorem o1frameT_frame (p : Parameters) (H : O1FrameInputTAll p) : O1FrameInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' hη' N
  obtain ⟨G, hG⟩ := H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' hη' N
  refine ⟨G, fun σ hσ β hβ j hj z => (measure_mono ?_).trans (hG σ hσ β hβ j hj z)⟩
  rintro h ⟨hev, hnot⟩
  refine ⟨hev, fun hT => hnot fun tol M hMN κ hκ => ?_⟩
  obtain ⟨B⟩ := hT tol M hMN κ hκ
  exact ⟨B.toO1FrameBundle⟩

/-- (iii) gives (iii)T: fewer bundles to treat. -/
theorem o1frameT_assembly_of_plain (p : Parameters) (H : O1AssemblyInputAll p) :
    O1AssemblyInputTAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀
  obtain ⟨t, ht, Ht⟩ := H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀
  refine ⟨t, ht, fun v σ j z => ?_⟩
  filter_upwards [Ht v σ j z] with h hh
  intro M
  obtain ⟨κ, hκ, hall⟩ := hh M
  exact ⟨κ, hκ, fun B => hall B.toO1FrameBundle⟩

/-- On the menu, star-frame and corrected assembly events, the construction data exist. -/
theorem o1frameT_data_of_mem {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ : ℝ} {K₀ : T18C7Consts}
    {t : ℝ} {N : ℕ} {v : ℤ → Space p.d} {σ j : ℤ} {z : Space p.d} {h : Distribution p.d}
    (hM : h ∈ o1pMenuSet p D E c c₁ K₀ t N (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))
    (hF : h ∈ o1pFrameTSet p D E c c₁ K₀ N (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))
    (hA : h ∈ o1pAssemblyTSet p D E c c₁ K₀ t v σ j z) :
    h ∈ o1realDataSet p D E c c₁ K₀ v σ j z := by
  obtain ⟨M, hMN⟩ := hM
  obtain ⟨κ, hκ, hall⟩ := hA M
  obtain ⟨B⟩ := hF _ M hMN κ hκ
  exact hall B

/-- **The corrected reduction: (ii), (i)T and (iii)T give `O1RealDataProbInputAll`.** Choose `t` by (iii)T, `N` by
(ii) at `(t, η'/2)`, the geometry by (i)T at `(η'/2, N)`, and add the failures. -/
theorem o1frameT_reduce (p : Parameters) (Hii : O1PortsInputAll p) (Hi : O1FrameInputTAll p)
    (Hiii : O1AssemblyInputTAll p) : O1RealDataProbInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' hη'
  obtain ⟨t, ht, HA⟩ := Hiii hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀
  obtain ⟨N, HM⟩ := Hii hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ t ht (η' / 2)
    (by positivity)
  obtain ⟨G, HF⟩ := Hi hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ (η' / 2)
    (by positivity) N
  refine ⟨G, fun σ hσ β hβ j hj z => ?_⟩
  have hnull : i11Law p (o1pAssemblyTSet p D E c c₁ K₀ t G.v σ j z)ᶜ = 0 :=
    ae_iff.mp (HA G.v σ j z)
  have hsub : o1slackEvent p D E c ARev b₂ G σ β z j ∩ (o1realDataSet p D E c c₁ K₀ G.v σ j z)ᶜ ⊆
      ((o1pMenuSet p D E c c₁ K₀ t N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ ∪
        (o1slackEvent p D E c ARev b₂ G σ β z j ∩
          (o1pFrameTSet p D E c c₁ K₀ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ)) ∪
      (o1pAssemblyTSet p D E c c₁ K₀ t G.v σ j z)ᶜ := by
    rintro h ⟨hev, hnd⟩
    by_contra hcon
    simp only [mem_union, mem_compl_iff, mem_inter_iff, not_or, not_and, not_not] at hcon
    obtain ⟨⟨hM, hF⟩, hA⟩ := hcon
    exact hnd (o1frameT_data_of_mem hM (hF hev) hA)
  calc i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩ (o1realDataSet p D E c c₁ K₀ G.v σ j z)ᶜ)
      ≤ i11Law p (((o1pMenuSet p D E c c₁ K₀ t N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ ∪
          (o1slackEvent p D E c ARev b₂ G σ β z j ∩
            (o1pFrameTSet p D E c c₁ K₀ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ)) ∪
          (o1pAssemblyTSet p D E c c₁ K₀ t G.v σ j z)ᶜ) := measure_mono hsub
    _ ≤ i11Law p ((o1pMenuSet p D E c c₁ K₀ t N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ ∪
          (o1slackEvent p D E c ARev b₂ G σ β z j ∩
            (o1pFrameTSet p D E c c₁ K₀ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ)) +
        i11Law p (o1pAssemblyTSet p D E c c₁ K₀ t G.v σ j z)ᶜ := measure_union_le _ _
    _ ≤ (ENNReal.ofReal (η' / 2) + ENNReal.ofReal (η' / 2)) + 0 := by
        rw [hnull]
        gcongr
        exact (measure_union_le _ _).trans
          (add_le_add (HM G.v σ j hj z) (HF σ hσ β hβ j hj z))
    _ = ENNReal.ofReal η' := by
        rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- **(ii), (i)T, (iii)T and (b♭) give the field-4 target** (`o1real_target`). -/
theorem o1frameT_target (p : Parameters) (Hii : O1PortsInputAll p) (Hi : O1FrameInputTAll p)
    (Hiii : O1AssemblyInputTAll p) (Hb : O1UniformProbInputAll p) :
    0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
      ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
      ∀ η : ℝ, 0 < η → O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ :=
  o1real_target p (o1frameT_reduce p Hii Hi Hiii) Hb

end PositiveQMetric

#print axioms PositiveQMetric.o1frameT_frame
#print axioms PositiveQMetric.o1frameT_assembly_of_plain
#print axioms PositiveQMetric.o1frameT_data_of_mem
#print axioms PositiveQMetric.o1frameT_reduce
#print axioms PositiveQMetric.o1frameT_target
