import PositiveQMetric.S21.T21R5R3

/-!
# T4a (finishing plan, field 3): the insertion gain `hgainI` of `T21R5cFieldInputs`

Target: the conjunct `hgainI` of `T21R5cSubsetRest` inside `T21R5cFieldInputs`
(`S21/T21R5c.lean`): for every field `g` with T21-R5c's full bin data `T21R5cBinData` and every
nonempty monochromatic label set `I ⊆ V`,
`D_{g-f_I}[K](K₁,K₂) ≤ D[K](K₁,K₂) − gain·|I|·q·S` (paper p. 96, text 5081–5085: "following the
original path through the baseline discounts gives directly `D_{h−f_I}(K₁,K₂) ≤ L − gkqS`").

**Probe finding (instantiation, class B).** The paper's original path is the *selected minimizing
competitor geodesic* of the endpoint problem (13.38), of length `L = D[K](K₁,K₂)` (Lemma 13.45).
`T21R5cBinData` keeps a unit-speed constrained geodesic between *some* point of `K₁` and *some*
point of `K₂` (`ConstrainedGeodesic`: minimizing between its own endpoints), but not that its
length is the set distance. The transfer has it (`t21r5_visited_mass_of_menu_data_shell` builds the
curve by `s21_exists_unitSpeed_setGeodesic` with `L := (s21SetDist …).toReal`) and drops it when
forming `T21R5VisitedMenuDataShell` / `T21R5cBinData`. From the bin data alone the paper's
argument gives the gain against the *path* length `L ≥ D[K](K₁,K₂)` (`t21r5sa_gain_of_binData`),
and the bin data bounds `L` only by `2 D[K](K₁,K₂) + O(ηS)` (good-time defect `≤ C/2`), so the
typed `hgainI` is OVER-DEMANDING (finishing plan §C.4). Repair: the bin data with the minimizing
geodesic, `T21R5SaBinDataM` (added: `L = (s21SetDist …).toReal`, and each label's good time in the
middle shell `r₁ < ‖P t‖ < r₂`; it implies `T21R5cBinData`, `t21r5sa_binData_of_binDataM`; the
transfer builds both, `t21r5sa_visited_mass_of_menu_data_shellM`).

**Second dropped datum (zone).** `T21R5cFieldInputs` asks every shift to have zero mean on the
Euclidean unit sphere; with profiles `≥ 0` and continuous, every profile vanishes there, so the
annular lower bound can only be asked for sites whose annulus misses that sphere. The paper says
so ("all microscopic supports avoid … the macro averaging sphere"); the transfer's labels lie in
the middle shell, which `T21R5cBinData` also drops. The profile bound is therefore asked on the
label zone `t21r5saZone` only.

**What is proved.** With the repaired bin data, `hgainI` holds (`t21r5sa_gain_of_binDataM`,
field form `t21r5sa_hgainI`, clause form `t21r5sa_hgainI_clause`), for any working field `Work`
whose labels carry the canonical own-region crossing bound `T21R5SaWorkCross` (the third clause of
`S21UpperEnv`, `t21r5sa_workCross_of_upperEnv`; the typed bin data does not carry it, so either it
is built into `Work`, `t21r5sa_workCross_refine`, or the bin data carries it,
`t21r5sa_hgainI_clauseE`, which the producer `t21r5c_visited_bin_data` can supply from its
`S21UpperEnv` hypothesis) and any profile
family with the annular lower bound `T21R5SaProfileGeom` (Proposition 13.42's "fixed insertion gain
on a confined baseline crossing"; the other clauses are those `T21R5cFieldInputs` already has).
The gain is `gain = (1 − e^{−ξ c₀}) a / C`. Argument: each label of `I` is visited at a good time
within `r/2` of its site, the path reaches the site from `P(0)`, which is `> ρ₂ r` away, so it
crosses the annulus `{ρ₁ r ≤ ‖· − z‖ ≤ ρ₂ r}` on an interval inside the label's visit hull; that
crossing costs `≥ a s_z / C ≥ a q S / C` in `D` (`E ≤ C D` and the crossing bound), the profile is
`≥ c₀` there and other profiles of the colour class vanish there (grid residues); the visit hulls
are disjoint; `s21_insertion_gain` then gives the bound.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 LQGMetric.MetricGeometry

/-! ### Elementary cubical-radius geometry -/

theorem t21r5sa_tri {d : ℕ} (x y z : Space d) :
    cubicalRadius (x - z) ≤ cubicalRadius (x - y) + cubicalRadius (y - z) := by
  unfold cubicalRadius
  have h : (fun i : Fin d => (x - z) i) =
      (fun i : Fin d => (x - y) i) + (fun i : Fin d => (y - z) i) := by
    funext i
    simp only [PiLp.sub_apply, Pi.add_apply]
    ring
  rw [h]
  exact norm_add_le _ _

theorem t21r5sa_symm {d : ℕ} (x y : Space d) : cubicalRadius (x - y) = cubicalRadius (y - x) := by
  unfold cubicalRadius
  have h : (fun i : Fin d => (x - y) i) = -(fun i : Fin d => (y - x) i) := by
    funext i
    simp only [PiLp.sub_apply, Pi.neg_apply]
    ring
  rw [h, norm_neg]

theorem t21r5sa_coord_le {d : ℕ} (x y : Space d) (l : Fin d) :
    |x l - y l| ≤ cubicalRadius (x - y) := by
  unfold cubicalRadius
  have h := norm_le_pi_norm (fun i : Fin d => (x - y) i) l
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h

/-- **Same-colour labels are far apart**: for two distinct sites of a bin universe with the same
grid residue mod `m + 1`, a point within `ρ₂ r` of the first is outside the region of the second
(regions within `(m+1) r / 8` of their sites, `8 ρ₂ < m + 1`). -/
theorem t21r5sa_sep {d : ℕ} (m : ℕ) (b : ℕ × ℤ) {ρ₂ : ℝ} (hm : 8 * ρ₂ < m + 1)
    (R : Space d → Set (Space d))
    (hR : ∀ i ∈ s21BinUniverse d b, ∀ y ∈ R i, ∀ l,
      |y l - i l| < (m + 1) * ((64 : ℝ) ^ b.2 / 4) / 2)
    {z z' : Space d} (hz : z ∈ s21BinUniverse d b) (hz' : z' ∈ s21BinUniverse d b)
    (hne : z ≠ z')
    (hcol : t21r5cGridCol d m ((64 : ℝ) ^ b.2 / 4) z = t21r5cGridCol d m ((64 : ℝ) ^ b.2 / 4) z')
    {y : Space d} (hy : cubicalRadius (y - z) ≤ ρ₂ * (64 : ℝ) ^ b.2) : y ∉ R z' := by
  intro hyR
  have hr0 : (0 : ℝ) < (64 : ℝ) ^ b.2 := by positivity
  have hu : (0 : ℝ) < (64 : ℝ) ^ b.2 / 4 := by positivity
  set R' : Space d → Set (Space d) := fun x =>
    R x ∪ {y | cubicalRadius (y - x) ≤ ρ₂ * (64 : ℝ) ^ b.2} with hR'def
  have hR' : ∀ x ∈ (gridIndex d (⌈4 / ((64 : ℝ) ^ b.2 / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ b.2 / 4)), ∀ y ∈ R' x, ∀ l,
      |y l - x l| < (m + 1) * ((64 : ℝ) ^ b.2 / 4) / 2 := by
    intro x hx y hy l
    rcases hy with hy | hy
    · exact hR x hx y hy l
    · have h1 := t21r5sa_coord_le y x l
      have h2 : cubicalRadius (y - x) ≤ ρ₂ * (64 : ℝ) ^ b.2 := hy
      have h3 : ρ₂ * (64 : ℝ) ^ b.2 < (m + 1) * ((64 : ℝ) ^ b.2 / 4) / 2 := by
        have : (m + 1) * ((64 : ℝ) ^ b.2 / 4) / 2 = (m + 1) / 8 * (64 : ℝ) ^ b.2 := by ring
        rw [this]
        exact mul_lt_mul_of_pos_right (by linarith) hr0
      linarith
  have hdisj := t21r5cGridCol_disjoint m hu (⌈4 / ((64 : ℝ) ^ b.2 / 4)⌉₊ + 1) R' hR'
    (t21r5cGridCol d m ((64 : ℝ) ^ b.2 / 4) z)
  have hzS : z ∈ (↑(((gridIndex d (⌈4 / ((64 : ℝ) ^ b.2 / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ b.2 / 4))).filter
      fun x => t21r5cGridCol d m ((64 : ℝ) ^ b.2 / 4) x =
        t21r5cGridCol d m ((64 : ℝ) ^ b.2 / 4) z) : Set (Space d)) :=
    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz, rfl⟩)
  have hz'S : z' ∈ (↑(((gridIndex d (⌈4 / ((64 : ℝ) ^ b.2 / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ b.2 / 4))).filter
      fun x => t21r5cGridCol d m ((64 : ℝ) ^ b.2 / 4) x =
        t21r5cGridCol d m ((64 : ℝ) ^ b.2 / 4) z) : Set (Space d)) :=
    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz', hcol.symm⟩)
  have hD : Disjoint (R' z) (R' z') := hdisj hzS hz'S hne
  exact Set.disjoint_left.mp hD (Or.inr hy) (Or.inl hyR)

/-- Values strictly inside `(r₁, r₂)` on an open interval stay in `[r₁, r₂]` on its closure. -/
theorem t21r5sa_Icc_of_Ioo {φ : ℝ → ℝ} {α β r₁ r₂ : ℝ} (hαβ : α < β)
    (hφ : ContinuousOn φ (Icc α β)) (h : ∀ τ ∈ Ioo α β, r₁ < φ τ ∧ φ τ < r₂) :
    ∀ τ ∈ Icc α β, r₁ ≤ φ τ ∧ φ τ ≤ r₂ := by
  intro τ hτ
  have hcl : closure (Ioo α β) = Icc α β := closure_Ioo hαβ.ne
  have h1 : φ '' closure (Ioo α β) ⊆ closure (φ '' Ioo α β) :=
    ContinuousOn.image_closure (by rw [hcl]; exact hφ)
  have h2 : closure (φ '' Ioo α β) ⊆ Icc r₁ r₂ := by
    refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(h s hs).1.le, (h s hs).2.le⟩
  have h3 : φ τ ∈ Icc r₁ r₂ := h2 (h1 ⟨τ, by rw [hcl]; exact hτ, rfl⟩)
  exact h3

/-- **Crossing back to the outside**: a continuous path on `[0, L]` that is within `r₁` of `z`
at time `t` and at least `r₂ > r₁` away at time `0` crosses the closed annulus
`{r₁ ≤ ‖· − z‖ ≤ r₂}` on an interval `[α, β] ⊆ [0, t]` from its outer to its inner boundary. -/
theorem t21r5sa_crossing {d : ℕ} (P : ℝ → Space d) {L t r₁ r₂ : ℝ} (z : Space d)
    (hP : ContinuousOn P (Icc 0 L)) (ht : t ∈ Icc 0 L) (hr : r₁ < r₂)
    (hin : cubicalRadius (P t - z) ≤ r₁) (hout : r₂ ≤ cubicalRadius (P 0 - z)) :
    ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ t ∧ r₂ ≤ cubicalRadius (P α - z) ∧
      cubicalRadius (P β - z) ≤ r₁ ∧
      ∀ τ ∈ Icc α β, r₁ ≤ cubicalRadius (P τ - z) ∧ cubicalRadius (P τ - z) ≤ r₂ := by
  have hcr : Continuous (cubicalRadius : Space d → ℝ) := by unfold cubicalRadius; fun_prop
  set Q : ℝ → Space d := fun τ => P (t - τ) - z with hQ
  have hQc : ContinuousOn Q (Icc 0 t) := by
    have hm : ContinuousOn (fun τ : ℝ => t - τ) (Icc 0 t) :=
      (continuous_const.sub continuous_id).continuousOn
    refine (hP.comp hm ?_).sub continuousOn_const
    intro τ hτ
    exact ⟨by linarith [hτ.2], by linarith [hτ.1, ht.2]⟩
  have h0 : cubicalRadius (Q 0 - 0) ≤ r₁ := by simpa [hQ] using hin
  have h1 : r₂ ≤ cubicalRadius (Q t - 0) := by simpa [hQ] using hout
  obtain ⟨a', b', ha', hab', hb', hfa, hfb, hmid⟩ :=
    t21r5_crossing_interval Q ht.1 hQc hr h0 h1
  refine ⟨t - b', t - a', by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · simpa [hQ, sub_sub_cancel] using hfb
  · simpa [hQ, sub_sub_cancel] using hfa
  · refine t21r5sa_Icc_of_Ioo (by linarith) ?_ ?_
    · refine hcr.comp_continuousOn ((hP.mono ?_).sub continuousOn_const)
      exact Icc_subset_Icc (by linarith) (by linarith [ht.2])
    · intro τ hτ
      have h := hmid (t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      simpa [hQ, sub_sub_cancel] using h

/-! ### The named properties of the working field and of the profiles -/

/-- **The canonical own-region crossing bound of the working labels** (at levels of `J`, sites in
`{‖z‖ ≤ 5}`): crossing the annulus `{ρ₁ r ≤ ‖· − z‖ ≤ ρ₂ r}`, `r = 64^j`, costs at least
`a s_r(z)` in the canonical metric. With `ρ₁ = 1/2`, `ρ₂ = 3` it is the third clause of
`S21UpperEnv` (`t21r5sa_workCross_of_upperEnv`). -/
def T21R5SaWorkCross (p : Parameters) (E : ExtMetric (Space p.d)) (g : Distribution p.d)
    (Work : Space p.d → ℤ → Prop) (a ρ₁ ρ₂ : ℝ) (J : Set ℤ) : Prop :=
  ∀ j ∈ J, ∀ z : Space p.d, cubicalRadius z ≤ 5 → Work z j →
    ∀ x y : Space p.d, cubicalRadius (x - z) ≤ ρ₁ * (64 : ℝ) ^ j →
      ρ₂ * (64 : ℝ) ^ j ≤ cubicalRadius (y - z) →
        ENNReal.ofReal (a * s21Unit p ((64 : ℝ) ^ j) z g) ≤ E (x, y)

/-- The crossing event of one label `(z, j)`. -/
def T21R5SaCrossAt (p : Parameters) (E : ExtMetric (Space p.d)) (g : Distribution p.d)
    (a ρ₁ ρ₂ : ℝ) (z : Space p.d) (j : ℤ) : Prop :=
  ∀ x y : Space p.d, cubicalRadius (x - z) ≤ ρ₁ * (64 : ℝ) ^ j →
    ρ₂ * (64 : ℝ) ^ j ≤ cubicalRadius (y - z) →
      ENNReal.ofReal (a * s21Unit p ((64 : ℝ) ^ j) z g) ≤ E (x, y)

/-- The upper environment's third clause is the crossing bound at `(ρ₁, ρ₂) = (1/2, 3)`. -/
theorem t21r5sa_workCross_of_upperEnv {p : Parameters} {E : ExtMetric (Space p.d)}
    {g : Distribution p.d} {Work : Space p.d → ℤ → Prop} {C κ lam a ρ' : ℝ} {J : Set ℤ}
    (h : S21UpperEnv p E g Work C κ lam a ρ' J) :
    T21R5SaWorkCross p E g Work a (1 / 2) 3 J := by
  intro j hj z hz hw x y hx hy
  obtain ⟨-, -, -, -, hcr⟩ := h j hj z hz hw
  exact hcr x y (by linarith) hy

/-- **The crossing bound built into the working field**: restricting `Work` to labels carrying
their crossing event gives `T21R5SaWorkCross` at *every* field (no environment needed). -/
theorem t21r5sa_workCross_refine (p : Parameters) (E : ExtMetric (Space p.d))
    (g : Distribution p.d) (Work : Space p.d → ℤ → Prop) (a ρ₁ ρ₂ : ℝ) (J : Set ℤ) :
    T21R5SaWorkCross p E g (fun z j => Work z j ∧ T21R5SaCrossAt p E g a ρ₁ ρ₂ z j) a ρ₁ ρ₂ J :=
  fun _ _ _ _ hw => hw.2

/-- The refinement keeps the upper environment (fewer labels). -/
theorem t21r5sa_upperEnv_refine {p : Parameters} {E : ExtMetric (Space p.d)}
    {g : Distribution p.d} {Work Work' : Space p.d → ℤ → Prop} {C κ lam a ρ' : ℝ} {J : Set ℤ}
    (hsub : ∀ z j, Work' z j → Work z j) (h : S21UpperEnv p E g Work C κ lam a ρ' J) :
    S21UpperEnv p E g Work' C κ lam a ρ' J :=
  fun j hj z hz hw => h j hj z hz (hsub z j hw)

/-- **The gain geometry of a label profile family at a bin `b`** (`r = 64^{b.2}`): nonnegative
profiles, positive support inside the regions, regions within `(m+1) r / 8` of their sites (these
three are clauses of `T21R5cFieldInputs`), and Proposition 13.42's fixed insertion gain on the
confined baseline crossing: the profile of each site *of the label zone `Zn`* is `≥ c₀` on the
annulus `{ρ₁ r ≤ ‖· − z‖ ≤ ρ₂ r}`. The zone is needed: `T21R5cFieldInputs` asks every shift to
have zero mean on the unit sphere, so (profiles `≥ 0`, continuous) every profile vanishes on the
unit sphere, and sites whose annulus meets it cannot carry the bound. The transfer's labels lie in
the middle shell, far from that sphere (`t21r5saZone`). -/
def T21R5SaProfileGeom (d : ℕ) (f : Space d → Space d → ℝ) (R : Space d → Set (Space d))
    (m : ℕ) (b : ℕ × ℤ) (ρ₁ ρ₂ c₀ : ℝ) (Zn : Set (Space d)) : Prop :=
  (∀ i x, 0 ≤ f i x) ∧ (∀ i, s21BSupp f i ⊆ R i) ∧
  (∀ i ∈ s21BinUniverse d b, ∀ y ∈ R i, ∀ l,
    |y l - i l| < (m + 1) * ((64 : ℝ) ^ b.2 / 4) / 2) ∧
  (∀ i ∈ s21BinUniverse d b, i ∈ Zn → ∀ y : Space d,
    ρ₁ * (64 : ℝ) ^ b.2 ≤ cubicalRadius (y - i) →
    cubicalRadius (y - i) ≤ ρ₂ * (64 : ℝ) ^ b.2 → c₀ ≤ f i y)

/-- **The label zone** of the middle shell `{r₁ < ‖·‖ < r₂}` at label scale `r`: sites within
`r/2` of a point of the shell. -/
def t21r5saZone (d : ℕ) (r₁ r₂ r : ℝ) : Set (Space d) :=
  {z | r₁ - r / 2 < cubicalRadius z ∧ cubicalRadius z < r₂ + r / 2}

/-! ### The repaired bin data: the geodesic is the set minimizer -/

/-- **`T21R5cBinData` with the minimizing geodesic**: verbatim `T21R5cBinData`, plus the
conjunct `L = D[K](K₁,K₂)` (the curve is the selected minimizer of the endpoint problem (13.38),
as the transfer builds it) and the location of each label's good time in the middle shell
`{r₁ < ‖·‖ < r₂}` (also built by the transfer, and dropped by `T21R5cBinData`). -/
def T21R5SaBinDataM (p : Parameters) (D E : ExtMetric (Space p.d)) (g : Distribution p.d)
    (Work : Space p.d → ℤ → Prop) (C η δ ℓ₀ AH ρ r₁ r₂ : ℝ) (J : Set ℤ)
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : ℕ × ℤ)
    (V : Finset (Space p.d)) : Prop :=
  (∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y)) ∧
  s21SetDist D (cappedConstraint 0 1)
      (s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g))
      (s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g)) ≤
    ENNReal.ofReal (AH * s21Unit p 1 0 g) ∧
  ENNReal.ofReal (C * (s21SetDist D (cappedConstraint 0 1)
      (s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g))
      (s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g))).toReal -
      δ * s21Unit p 1 0 g) ≤
    s21SetDist E (cappedConstraint 0 1)
      (s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g))
      (s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g)) ∧
  ∃ (L : ℝ) (Qp : ℝ → cappedConstraint (0 : Space p.d) 1),
    ℓ₀ * s21Unit p 1 0 g ≤ L ∧ L ≤ AH * s21Unit p 1 0 g ∧
    L = (s21SetDist D (cappedConstraint 0 1)
      (s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g))
      (s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g))).toReal ∧
    (Qp 0 : Space p.d) ∈ s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g) ∧
    (Qp L : Space p.d) ∈ s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g) ∧
    ConstrainedGeodesic D (cappedConstraint 0 1) Qp 0 L ∧
    HasUnitSpeedOn (D.pt ∘ fun t => (Qp t : Space p.d)) (Icc 0 L) ∧
    ContinuousOn (fun t => (Qp t : Space p.d)) (Icc 0 L) ∧
    ∃ F : Finset (ℤ × Space p.d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
      (∀ i ∈ F, ∃ t ∈ Icc 0 L,
        S21GoodTime E (cappedConstraint (0 : Space p.d) 1) Qp L C (C / 2) t ∧
        2 * ρ * 1 < cubicalRadius ((Qp t : Space p.d) - (Qp 0 : Space p.d)) ∧
        2 * ρ * 1 < cubicalRadius ((Qp t : Space p.d) - (Qp L : Space p.d)) ∧
        r₁ < cubicalRadius ((Qp t : Space p.d) - 0) ∧ cubicalRadius ((Qp t : Space p.d) - 0) < r₂ ∧
        cubicalRadius ((Qp t : Space p.d) - i.2) < (64 : ℝ) ^ i.1 / 2) ∧
      V = (F.filter (fun i => ((⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
        s21Unit p 1 0 g)⁻¹⌉₊, i.1) : ℕ × ℤ) = b)).image Prod.snd

/-- The repaired bin data is the old bin data plus two conjuncts (so a premise on it asks less). -/
theorem t21r5sa_binData_of_binDataM {p : Parameters} {D E : ExtMetric (Space p.d)}
    {g : Distribution p.d} {Work : Space p.d → ℤ → Prop} {C η δ ℓ₀ AH ρ r₁ r₂ : ℝ} {J : Set ℤ}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)} {e : (Fin p.d → ℚ) × (Fin p.d → ℚ)} {b : ℕ × ℤ}
    {V : Finset (Space p.d)}
    (h : T21R5SaBinDataM p D E g Work C η δ ℓ₀ AH ρ r₁ r₂ J V₁ V₂ U₁ U₂ e b V) :
    T21R5cBinData p D E g Work C η δ ℓ₀ AH ρ J V₁ V₂ U₁ U₂ e b V := by
  obtain ⟨h1, h2, h3, L, Qp, h4, h5, -, h6, h7, h8, h9, h10, F, hF1, hF2, hF3, hV⟩ := h
  refine ⟨h1, h2, h3, L, Qp, h4, h5, h6, h7, h8, h9, h10, F, hF1, hF2, fun i hi => ?_, hV⟩
  obtain ⟨t, ht, k1, k2, k3, -, -, k4⟩ := hF3 i hi
  exact ⟨t, ht, k1, k2, k3, k4⟩

/-! ### The insertion gain along the bin path -/

/-- The bin class gives `q S ≤ s_r(z)`, `q = 2^{-n}`. -/
theorem t21r5sa_unit_lower (p : Parameters) (g : Distribution p.d) {r : ℝ} (hr : 0 < r)
    (z : Space p.d) {n : ℕ}
    (hn : ⌈Real.logb 2 (s21Unit p r z g / s21Unit p 1 0 g)⁻¹⌉₊ = n) :
    (2 : ℝ)⁻¹ ^ n * s21Unit p 1 0 g ≤ s21Unit p r z g := by
  have hs : 0 < s21Unit p r z g := s21Unit_pos p hr z g
  have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
  have hx : 0 < (s21Unit p r z g / s21Unit p 1 0 g)⁻¹ := by positivity
  have h1 : Real.logb 2 (s21Unit p r z g / s21Unit p 1 0 g)⁻¹ ≤ (n : ℝ) := by
    rw [← hn]; exact Nat.le_ceil _
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hx, Real.rpow_natCast,
    inv_div, div_le_iff₀ hs] at h1
  have h2n : (2 : ℝ)⁻¹ ^ n * 2 ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  have hq : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
  calc (2 : ℝ)⁻¹ ^ n * s21Unit p 1 0 g ≤ (2 : ℝ)⁻¹ ^ n * (2 ^ n * s21Unit p r z g) :=
        mul_le_mul_of_nonneg_left h1 hq
    _ = s21Unit p r z g := by rw [← mul_assoc, h2n, one_mul]

open Classical in
/-- **The insertion gain along the bin path** (paper text 5081–5085, with Proposition 13.42's
baseline crossing): for the unit-speed constrained `D`-geodesic of length `L` of the bin data,
labels with the canonical crossing bound (`T21R5SaWorkCross`), profiles with the annular lower
bound (`T21R5SaProfileGeom`), and every monochromatic `I ⊆ V`:
`D_{g-f_I}[K](K₁,K₂) ≤ L − (1 − e^{−ξ c₀}) (a/C) |I| q S`. Only the path data of the bin data is
used (not the near-maximality nor the good-time defect). -/
theorem t21r5sa_gain_path (p : Parameters) {D E : ExtMetric (Space p.d)} {g : Distribution p.d}
    {Work : Space p.d → ℤ → Prop} {C a ρ ρ₁ ρ₂ c₀ L : ℝ} {J : Set ℤ}
    {K₁ K₂ : Set (Space p.d)} {b : ℕ × ℤ} {f : Space p.d → Space p.d → ℝ}
    {R : Space p.d → Set (Space p.d)} {m : ℕ}
    (hC : 0 < C) (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀) (hρ₁ : 1 / 2 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (hρ₂ : ρ₂ ≤ 3) (hm : 8 * ρ₂ < m + 1) (hr1 : (64 : ℝ) ^ b.2 ≤ 1)
    (hfar : (ρ₂ + 1 / 2) * (64 : ℝ) ^ b.2 ≤ 2 * ρ)
    (hwork : T21R5SaWorkCross p E g Work a ρ₁ ρ₂ J)
    {Zn : Set (Space p.d)} (hgeom : T21R5SaProfileGeom p.d f R m b ρ₁ ρ₂ c₀ Zn)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (Qp : ℝ → cappedConstraint (0 : Space p.d) 1)
    (hQ0 : (Qp 0 : Space p.d) ∈ K₁) (hQL : (Qp L : Space p.d) ∈ K₂)
    (hgeo : ConstrainedGeodesic D (cappedConstraint 0 1) Qp 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (Qp t : Space p.d)) (Icc 0 L))
    (hcont : ContinuousOn (fun t => (Qp t : Space p.d)) (Icc 0 L))
    (F : Finset (ℤ × Space p.d)) (hF1 : ∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1)
    (hF2 : ∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet (fun t => (Qp t : Space p.d)) L ((64 : ℝ) ^ i'.1) i'.2))))
    (hF4 : ∀ i ∈ F, ∃ t ∈ Icc 0 L,
        2 * ρ * 1 < cubicalRadius ((Qp t : Space p.d) - (Qp 0 : Space p.d)) ∧
        cubicalRadius ((Qp t : Space p.d) - i.2) < (64 : ℝ) ^ i.1 / 2)
    (V : Finset (Space p.d))
    (hV : V = (F.filter (fun i => ((⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
        s21Unit p 1 0 g)⁻¹⌉₊, i.1) : ℕ × ℤ) = b)).image Prod.snd)
    (hVU : V ⊆ s21BinUniverse p.d b) (hzoneV : ∀ z ∈ V, z ∈ Zn)
    (I : Finset (Space p.d)) (hIV : I ⊆ V)
    (hmono : ∃ c, ∀ x ∈ I, t21r5cGridCol p.d m ((64 : ℝ) ^ b.2 / 4) x = c) :
    (s21DiscountedDist D p.ξ.1 f (cappedConstraint 0 1) K₁ K₂ I).toReal ≤
      L - (1 - Real.exp (-(p.ξ.1 * c₀))) * a / C * I.card * (2 : ℝ)⁻¹ ^ b.1 *
        s21Unit p 1 0 g := by
  obtain ⟨hf0, hsupp, hRloc, hlowf⟩ := hgeom
  have hr0 : (0 : ℝ) < (64 : ℝ) ^ b.2 := by positivity
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  have hL0 : 0 ≤ L := hgeo.1.1
  set P : ℝ → Space p.d := fun t => (Qp t : Space p.d) with hPdef
  -- the crossing interval of each label of `V`
  have hlab : ∀ z ∈ V, ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ L ∧ ∃ i ∈ F, i.2 = z ∧
      Icc α β ⊆ Icc (sInf (s21VisitSet P L ((64 : ℝ) ^ i.1) i.2))
        (sSup (s21VisitSet P L ((64 : ℝ) ^ i.1) i.2)) ∧
      (∀ τ ∈ Icc α β, ρ₁ * (64 : ℝ) ^ b.2 ≤ cubicalRadius (P τ - z) ∧
        cubicalRadius (P τ - z) ≤ ρ₂ * (64 : ℝ) ^ b.2) ∧
      a * ((2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g) ≤ C * (β - α) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hiF, hib⟩ := Finset.mem_filter.mp hi
    have hi1 : i.1 = b.2 := by rw [← hib]
    have hin1 : ⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g / s21Unit p 1 0 g)⁻¹⌉₊ = b.1 := by
      rw [← hib]
    obtain ⟨t, ht, hfar0, hnear⟩ := hF4 i hiF
    rw [hi1] at hnear hin1
    have hin : cubicalRadius (P t - i.2) ≤ ρ₁ * (64 : ℝ) ^ b.2 := by
      have : (64 : ℝ) ^ b.2 / 2 ≤ ρ₁ * (64 : ℝ) ^ b.2 := by nlinarith
      exact (le_of_lt hnear).trans this
    have hout : ρ₂ * (64 : ℝ) ^ b.2 ≤ cubicalRadius (P 0 - i.2) := by
      have h1 := t21r5sa_tri (P t) i.2 (P 0)
      have h2 : cubicalRadius (i.2 - P 0) = cubicalRadius (P 0 - i.2) := t21r5sa_symm _ _
      have h3 : 2 * ρ * 1 < cubicalRadius (P t - P 0) := hfar0
      linarith
    obtain ⟨α, β, hα, hαβ, hβt, hαout, hβin, hann⟩ :=
      t21r5sa_crossing P i.2 hcont ht (mul_lt_mul_of_pos_right hρ₁₂ hr0) hin hout
    refine ⟨α, β, hα, hαβ, hβt.trans ht.2, i, hiF, rfl, ?_, hann, ?_⟩
    · intro τ hτ
      have hbdd : BddAbove (s21VisitSet P L ((64 : ℝ) ^ i.1) i.2) := ⟨L, fun x hx => hx.1.2⟩
      have hbddB : BddBelow (s21VisitSet P L ((64 : ℝ) ^ i.1) i.2) := ⟨0, fun x hx => hx.1.1⟩
      have hmem : τ ∈ s21VisitSet P L ((64 : ℝ) ^ i.1) i.2 := by
        refine ⟨⟨hα.trans hτ.1, hτ.2.trans (hβt.trans ht.2)⟩, ?_⟩
        rw [hi1]
        have := (hann τ hτ).2
        nlinarith
      exact ⟨csInf_le hbddB hmem, le_csSup hbdd hmem⟩
    · -- the site lies in `{‖z‖ ≤ 5}`
      have hz5 : cubicalRadius i.2 ≤ 5 := by
        have hPt : cubicalRadius (P t - 0) ≤ 4 * 1 := (Qp t).2.2
        have h1 := t21r5sa_tri i.2 (P t) 0
        have h2 : cubicalRadius (i.2 - P t) = cubicalRadius (P t - i.2) := t21r5sa_symm _ _
        rw [sub_zero] at h1
        nlinarith
      have hcr := hwork i.1 (hF1 i hiF).1 i.2 hz5 (hF1 i hiF).2 (P β) (P α)
        (by rw [hi1]; exact hβin) (by rw [hi1]; exact hαout)
      rw [hi1] at hcr
      have hlen : D.len P α β = ENNReal.ofReal (β - α) :=
        curveLength_of_hasUnitSpeedOn hunit ⟨hα, by linarith [hαβ, hβt, ht.2]⟩
          ⟨by linarith, hβt.trans ht.2⟩
      have hDle : D (P α, P β) ≤ ENNReal.ofReal (β - α) := (D.le_len P hαβ.le).trans hlen.le
      have hE : ENNReal.ofReal (a * s21Unit p ((64 : ℝ) ^ b.2) i.2 g) ≤
          ENNReal.ofReal (C * (β - α)) := by
        calc ENNReal.ofReal (a * s21Unit p ((64 : ℝ) ^ b.2) i.2 g) ≤ E (P β, P α) := hcr
          _ = E (P α, P β) := E.comm _ _
          _ ≤ ENNReal.ofReal C * D (P α, P β) := hCE _ _
          _ ≤ ENNReal.ofReal C * ENNReal.ofReal (β - α) := by gcongr
          _ = ENNReal.ofReal (C * (β - α)) := (ENNReal.ofReal_mul hC.le).symm
      have hE' := (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hC.le (sub_nonneg.mpr hαβ.le))).mp hE
      have hsz := t21r5sa_unit_lower p g hr0 i.2 hin1
      calc a * ((2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g) ≤ a * s21Unit p ((64 : ℝ) ^ b.2) i.2 g :=
            mul_le_mul_of_nonneg_left hsz ha
        _ ≤ C * (β - α) := hE'
  choose! α β hα hαβ hβL idx hidx hidx2 hhull hann hcost using hlab
  -- the gain of each label
  set θ : ℝ := 1 - Real.exp (-(p.ξ.1 * c₀)) with hθ
  set G : Space p.d → ℝ := fun z => θ * (β z - α z) with hG
  have hIU : ∀ z ∈ I, z ∈ s21BinUniverse p.d b := fun z hz => hVU (hIV hz)
  have hdisj : ∀ z ∈ I, ∀ z' ∈ I, z ≠ z' → β z ≤ α z' ∨ β z' ≤ α z := by
    intro z hz z' hz' hne
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hidxne : idx z ≠ idx z' := by
      intro h
      apply hne
      have h' := congrArg Prod.snd h
      rwa [hidx2 z (hIV hz), hidx2 z' (hIV hz')] at h'
    have hD := (hF2 (idx z) (hidx z (hIV hz)) (idx z') (hidx z' (hIV hz')) hidxne).mono
      (hhull z (hIV hz)) (hhull z' (hIV hz'))
    have hx1 : max (α z) (α z') ∈ Icc (α z) (β z) :=
      ⟨le_max_left _ _, max_le (hαβ z (hIV hz)).le h1.le⟩
    have hx2 : max (α z) (α z') ∈ Icc (α z') (β z') :=
      ⟨le_max_right _ _, max_le h2.le (hαβ z' (hIV hz')).le⟩
    exact Set.disjoint_left.mp hD hx1 hx2
  have hother : ∀ z ∈ I, ∀ z' ∈ I, z' ≠ z → ∀ τ ∈ Icc (α z) (β z), f z' (P τ) = 0 := by
    intro z hz z' hz' hne τ hτ
    obtain ⟨c, hc⟩ := hmono
    have hnot : P τ ∉ R z' := t21r5sa_sep m b hm R hRloc (hIU z hz) (hIU z' hz') (Ne.symm hne)
      ((hc z hz).trans (hc z' hz').symm) (hann z (hIV hz) τ hτ).2
    exact le_antisymm (not_lt.mp fun hpos => hnot (hsupp z' hpos)) (hf0 z' _)
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [Real.exp_pos (-(p.ξ.1 * c₀))]
  have hgain_le : ∀ z ∈ I, G z ≤ β z - α z := fun z hz =>
    mul_le_of_le_one_left (sub_nonneg.mpr (hαβ z (hIV hz)).le) hθ1
  have hgain : ∀ z ∈ I, D.weightedLen (s21DiscountWeight p.ξ.1 f {z}) P (α z) (β z) ≤
      ENNReal.ofReal (β z - α z - G z) := by
    intro z hz
    have hzV := hIV hz
    have hw : ∀ s ∈ Icc (α z) (β z),
        s21DiscountWeight p.ξ.1 f {z} (P s) ≤ Real.exp (-(p.ξ.1 * c₀)) := by
      intro s hs
      simp only [s21DiscountWeight, Finset.sum_singleton]
      apply Real.exp_le_exp.mpr
      have h := hlowf z (hIU z hz) (hzoneV z hzV) (P s) (hann z hzV s hs).1 (hann z hzV s hs).2
      nlinarith
    have h1 : D.weightedLen (s21DiscountWeight p.ξ.1 f {z}) P (α z) (β z) ≤
        ENNReal.ofReal (Real.exp (-(p.ξ.1 * c₀))) * D.len P (α z) (β z) :=
      HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength (fun s hs => hw s hs)
    have hlen : D.len P (α z) (β z) = ENNReal.ofReal (β z - α z) :=
      curveLength_of_hasUnitSpeedOn hunit
        ⟨hα z hzV, by linarith [hαβ z hzV, hβL z hzV]⟩ ⟨by linarith [hα z hzV, hαβ z hzV],
          hβL z hzV⟩
    rw [hlen, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1
    simp only [hG, hθ]
    ring
  have hP : D.IsCurve P 0 L := hgeo.1
  have hK : MapsTo P (Icc 0 L) (cappedConstraint 0 1) := fun t _ => (Qp t).2
  have hmain := s21_insertion_gain D hξ hf0 (cappedConstraint 0 1) K₁ K₂ P hP hunit hK hQ0 hQL I
    α β G (fun z hz => ⟨hα z (hIV hz), hαβ z (hIV hz), hβL z (hIV hz)⟩) hdisj hother hgain_le
    hgain
  -- the visit intervals fit in `[0, L]`
  have hsumL : ∑ z ∈ I, (β z - α z) ≤ L := by
    have h := SupercriticalLQGUniqueness.Uniqueness.EndSaving.Choices.chain_bound I α β
      (fun _ _ => (0 : ℝ≥0∞)) (fun x y => ENNReal.ofReal (y - x))
      (fun _ _ _ _ _ => by simp)
      (fun x y z hxy hyz => by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz)]
        congr 1
        ring)
      0 L hL0 (fun z hz => hαβ z (hIV hz)) (fun z hz => ⟨hα z (hIV hz), hβL z (hIV hz)⟩) hdisj
      (fun _ _ _ _ _ _ => by simp)
    simp only [zero_add, Finset.sum_const_zero, add_zero, sub_zero] at h
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z hz => sub_nonneg.mpr (hαβ z (hIV hz)).le)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hL0).mp h
  have hsumG : ∑ z ∈ I, G z ≤ L :=
    (Finset.sum_le_sum hgain_le).trans hsumL
  have hreal : (s21DiscountedDist D p.ξ.1 f (cappedConstraint 0 1) K₁ K₂ I).toReal ≤
      L - ∑ z ∈ I, G z := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  -- each gain is at least `θ (a/C) q S`
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg, Real.exp_le_one_iff]
    have := mul_nonneg hξ hc₀
    linarith
  have hlow : ∀ z ∈ I, θ * a / C * ((2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g) ≤ G z := by
    intro z hz
    have h := hcost z (hIV hz)
    have h' : a * ((2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g) / C ≤ β z - α z := by
      rw [div_le_iff₀ hC]; linarith
    calc θ * a / C * ((2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g)
        = θ * (a * ((2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g) / C) := by ring
      _ ≤ θ * (β z - α z) := mul_le_mul_of_nonneg_left h' hθ0
      _ = G z := by simp only [hG]
  have hcard := Finset.card_nsmul_le_sum I G _ hlow
  rw [nsmul_eq_mul] at hcard
  calc (s21DiscountedDist D p.ξ.1 f (cappedConstraint 0 1) K₁ K₂ I).toReal
      ≤ L - ∑ z ∈ I, G z := hreal
    _ ≤ L - (I.card : ℝ) * (θ * a / C * ((2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g)) := by linarith
    _ = L - θ * a / C * I.card * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g := by ring


/-! ### The gain from the bin data: as typed (against the path length) and repaired -/

/-- **What the bin data gives, as typed**: the bin path has a length `L ≥ D[K](K₁,K₂)` (at most
`A_H S`), and every monochromatic `I ⊆ V` saves `(1 − e^{−ξ c₀}) (a/C) |I| q S` against `L`.
`hgainI` asks the saving against `D[K](K₁,K₂)` instead; the bin data does not say `L` equals it. -/
theorem t21r5sa_gain_of_binData (p : Parameters) {D E : ExtMetric (Space p.d)}
    {g : Distribution p.d} {Work : Space p.d → ℤ → Prop} {C η δ ℓ₀ AH ρ a ρ₁ ρ₂ c₀ : ℝ}
    {J : Set ℤ} {V₁ V₂ U₁ U₂ : Set (Space p.d)} {e : (Fin p.d → ℚ) × (Fin p.d → ℚ)}
    {b : ℕ × ℤ} {V : Finset (Space p.d)} {f : Space p.d → Space p.d → ℝ}
    {R : Space p.d → Set (Space p.d)} {m : ℕ}
    (hC : 0 < C) (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀) (hρ₁ : 1 / 2 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (hρ₂ : ρ₂ ≤ 3) (hm : 8 * ρ₂ < m + 1) (hr1 : (64 : ℝ) ^ b.2 ≤ 1)
    (hfar : (ρ₂ + 1 / 2) * (64 : ℝ) ^ b.2 ≤ 2 * ρ)
    (hwork : T21R5SaWorkCross p E g Work a ρ₁ ρ₂ J)
    {Zn : Set (Space p.d)} (hgeom : T21R5SaProfileGeom p.d f R m b ρ₁ ρ₂ c₀ Zn)
    (hVU : V ⊆ s21BinUniverse p.d b) (hzoneV : ∀ z ∈ V, z ∈ Zn)
    (hbin : T21R5cBinData p D E g Work C η δ ℓ₀ AH ρ J V₁ V₂ U₁ U₂ e b V) :
    ∃ L : ℝ, (s21SetDist D (cappedConstraint 0 1) (s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g)) (s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g))).toReal ≤ L ∧
      L ≤ AH * s21Unit p 1 0 g ∧
      ∀ I ⊆ V, (∃ c, ∀ x ∈ I, t21r5cGridCol p.d m ((64 : ℝ) ^ b.2 / 4) x = c) →
        (s21DiscountedDist D p.ξ.1 f (cappedConstraint 0 1) (s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g)) (s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g)) I).toReal ≤
          L - (1 - Real.exp (-(p.ξ.1 * c₀))) * a / C * I.card * (2 : ℝ)⁻¹ ^ b.1 *
            s21Unit p 1 0 g := by
  obtain ⟨hCE, -, -, L, Qp, -, hLup, hQ0, hQL, hgeo, hunit, hcont, F, hF1, hF2, hF4, hV⟩ := hbin
  have hL0 : 0 ≤ L := hgeo.1.1
  refine ⟨L, ?_, hLup, fun I hIV hmono => ?_⟩
  · have h1 : s21SetDist D (cappedConstraint 0 1) (s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g)) (s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g)) ≤
        D.internal (cappedConstraint 0 1) (Qp 0, Qp L) :=
      (iInf₂_le _ hQ0).trans (iInf₂_le _ hQL)
    have h2 : D.internal (cappedConstraint 0 1) (Qp 0, Qp L) = ENNReal.ofReal L := by
      rw [← hgeo.2]
      have := curveLength_of_hasUnitSpeedOn hunit ⟨le_rfl, hL0⟩ ⟨hL0, le_rfl⟩
      rw [sub_zero] at this
      exact this
    exact ENNReal.toReal_le_of_le_ofReal hL0 (h1.trans h2.le)
  · exact t21r5sa_gain_path p hC ha hc₀ hρ₁ hρ₁₂ hρ₂ hm hr1 hfar hwork hgeom hCE Qp hQ0 hQL hgeo
      hunit hcont F hF1 hF2 (fun i hi => by
        obtain ⟨t, ht, -, h1, -, h2⟩ := hF4 i hi
        exact ⟨t, ht, h1, h2⟩) V hV hVU hzoneV I hIV hmono

/-- **`hgainI` on the repaired bin data** (the geodesic is the set minimizer): every monochromatic
`I ⊆ V` has `D_{g-f_I}[K](K₁,K₂) ≤ D[K](K₁,K₂) − (1 − e^{−ξ c₀}) (a/C) |I| q S`. -/
theorem t21r5sa_gain_of_binDataM (p : Parameters) {D E : ExtMetric (Space p.d)}
    {g : Distribution p.d} {Work : Space p.d → ℤ → Prop} {C η δ ℓ₀ AH ρ r₁ r₂ a ρ₁ ρ₂ c₀ : ℝ}
    {J : Set ℤ} {V₁ V₂ U₁ U₂ : Set (Space p.d)} {e : (Fin p.d → ℚ) × (Fin p.d → ℚ)}
    {b : ℕ × ℤ} {V : Finset (Space p.d)} {f : Space p.d → Space p.d → ℝ}
    {R : Space p.d → Set (Space p.d)} {m : ℕ}
    (hC : 0 < C) (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀) (hρ₁ : 1 / 2 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (hρ₂ : ρ₂ ≤ 3) (hm : 8 * ρ₂ < m + 1) (hr1 : (64 : ℝ) ^ b.2 ≤ 1)
    (hfar : (ρ₂ + 1 / 2) * (64 : ℝ) ^ b.2 ≤ 2 * ρ)
    (hwork : T21R5SaWorkCross p E g Work a ρ₁ ρ₂ J)
    (hgeom : T21R5SaProfileGeom p.d f R m b ρ₁ ρ₂ c₀ (t21r5saZone p.d r₁ r₂ ((64 : ℝ) ^ b.2)))
    (hVU : V ⊆ s21BinUniverse p.d b)
    (hbin : T21R5SaBinDataM p D E g Work C η δ ℓ₀ AH ρ r₁ r₂ J V₁ V₂ U₁ U₂ e b V)
    (I : Finset (Space p.d)) (hIV : I ⊆ V)
    (hmono : ∃ c, ∀ x ∈ I, t21r5cGridCol p.d m ((64 : ℝ) ^ b.2 / 4) x = c) :
    (s21DiscountedDist D p.ξ.1 f (cappedConstraint 0 1) (s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g)) (s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g)) I).toReal ≤
      (s21SetDist D (cappedConstraint 0 1) (s21EndpointSet E V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 g)) (s21EndpointSet E V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 g))).toReal -
        (1 - Real.exp (-(p.ξ.1 * c₀))) * a / C * I.card * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g := by
  obtain ⟨hCE, -, -, L, Qp, -, -, hLeq, hQ0, hQL, hgeo, hunit, hcont, F, hF1, hF2, hF4, hV⟩ :=
    hbin
  -- the visited sites lie in the label zone of the middle shell
  have hzoneV : ∀ z ∈ V, z ∈ t21r5saZone p.d r₁ r₂ ((64 : ℝ) ^ b.2) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hiF, hib⟩ := Finset.mem_filter.mp hi
    have hi1 : i.1 = b.2 := by rw [← hib]
    obtain ⟨t, -, -, -, -, hs1, hs2, hnear⟩ := hF4 i hiF
    rw [hi1] at hnear
    rw [sub_zero] at hs1 hs2
    have hA : cubicalRadius (Qp t : Space p.d) ≤
        cubicalRadius ((Qp t : Space p.d) - i.2) + cubicalRadius i.2 := by
      have := t21r5sa_tri (Qp t : Space p.d) i.2 0
      simpa only [sub_zero] using this
    have hB : cubicalRadius i.2 ≤
        cubicalRadius ((Qp t : Space p.d) - i.2) + cubicalRadius (Qp t : Space p.d) := by
      have := t21r5sa_tri i.2 (Qp t : Space p.d) 0
      rw [t21r5sa_symm i.2 (Qp t : Space p.d)] at this
      simpa only [sub_zero] using this
    exact ⟨by linarith, by linarith⟩
  rw [← hLeq]
  exact t21r5sa_gain_path p hC ha hc₀ hρ₁ hρ₁₂ hρ₂ hm hr1 hfar hwork hgeom hCE Qp hQ0 hQL hgeo
    hunit hcont F hF1 hF2 (fun i hi => by
      obtain ⟨t, ht, -, h1, -, -, -, h2⟩ := hF4 i hi
      exact ⟨t, ht, h1, h2⟩) V hV hVU hzoneV I hIV hmono

/-- The bins of `s21Bins` live at scales `64^{b.2} ≤ ε`. -/
theorem t21r5sa_bin_scale_le {B₀ θ₀ ε : ℝ} (hε : 0 < ε) {b : ℕ × ℤ}
    (hb : b ∈ s21Bins B₀ θ₀ ε) : (64 : ℝ) ^ b.2 ≤ ε := by
  have h2 := (Finset.mem_product.mp hb).2
  have h3 := ((s21_mem_winFinset hε).mp h2).2
  simpa using h3

/-! ### `hgainI` in the form of `T21R5cFieldInputs` -/

/-- **`hgainI` for one field datum** of `T21R5cFieldInputs`, on the repaired bin data: the data
tied to the rules (`Dm = Dcomp`, `K`, the menu endpoint sets at accuracy `ε^bexp/16`,
`Sf = s21Unit p 1 0`, `ξ`, grid-residue colours — all clauses of `T21R5cFieldInputs`), the
annular profile bound, `gain ≤ (1 − e^{−ξ c₀}) a / C`, a working field with the crossing bound,
and `(ρ₂ + 1/2) εS ≤ 2 ρm`, `εS ≤ 1`. -/
theorem t21r5sa_hgainI (p : Parameters) (Ecan Dcomp : Rule p) (X : T21R5cFieldData p.d)
    {C AH bexp ℓ₀ ρm r₁ r₂ a ρ₁ ρ₂ c₀ ε εS B₀ θ₀ : ℝ} {m : ℕ} {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    {J : Set ℤ} {e : (Fin p.d → ℚ) × (Fin p.d → ℚ)} {b : ℕ × ℤ}
    (hC : 0 < C) (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀) (hρ₁ : 1 / 2 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (hρ₂ : ρ₂ ≤ 3) (hm : 8 * ρ₂ < m + 1) (hε : ε ∈ Ioo 0 εS) (hεS1 : εS ≤ 1)
    (hεS : (ρ₂ + 1 / 2) * εS ≤ 2 * ρm) (hb : b ∈ s21Bins B₀ θ₀ ε)
    (hDm : ∀ G, X.Dm G = (Dcomp G).toExtMetric) (hK : X.K = cappedConstraint (0 : Space p.d) 1)
    (hK₁ : ∀ G, X.K₁f G = s21EndpointSet (Ecan G).toExtMetric V₁ U₁
      (HigherDimLFPP.ratPt e.1) (ε ^ bexp / 16 * s21Unit p 1 0 G))
    (hK₂ : ∀ G, X.K₂f G = s21EndpointSet (Ecan G).toExtMetric V₂ U₂
      (HigherDimLFPP.ratPt e.2) (ε ^ bexp / 16 * s21Unit p 1 0 G))
    (hSf : ∀ G, X.Sf G = s21Unit p 1 0 G) (hξ : X.ξ = p.ξ.1)
    (hcol : X.col = t21r5cGridCol p.d m ((64 : ℝ) ^ b.2 / 4))
    (hgeom : T21R5SaProfileGeom p.d X.f X.R m b ρ₁ ρ₂ c₀ (t21r5saZone p.d r₁ r₂ ((64 : ℝ) ^ b.2)))
    (hgain : X.gain ≤ (1 - Real.exp (-(p.ξ.1 * c₀))) * a / C)
    (g : Distribution p.d) (Work : Space p.d → ℤ → Prop)
    (hwork : T21R5SaWorkCross p (Ecan g).toExtMetric g Work a ρ₁ ρ₂ J)
    (V : Finset (Space p.d)) (hVU : V ⊆ s21BinUniverse p.d b)
    (hbin : T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g Work C
      (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ J V₁ V₂ U₁ U₂ e b V)
    (I : Finset (Space p.d)) (hIV : I ⊆ V) (hmono : ∃ c, ∀ x ∈ I, X.col x = c) :
    (s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) I).toReal ≤
      (s21SetDist (X.Dm g) X.K (X.K₁f g) (X.K₂f g)).toReal -
        X.gain * I.card * (2 : ℝ)⁻¹ ^ b.1 * X.Sf g := by
  have hr := t21r5sa_bin_scale_le hε.1 hb
  have hr1 : (64 : ℝ) ^ b.2 ≤ 1 := by linarith [hε.2]
  have hfar : (ρ₂ + 1 / 2) * (64 : ℝ) ^ b.2 ≤ 2 * ρm := by
    have h0 : 0 ≤ ρ₂ + 1 / 2 := by linarith
    nlinarith [hε.2]
  rw [hcol] at hmono
  have h := t21r5sa_gain_of_binDataM p hC ha hc₀ hρ₁ hρ₁₂ hρ₂ hm hr1 hfar hwork hgeom hVU hbin I
    hIV hmono
  rw [hDm, hK, hK₁, hK₂, hSf, hξ]
  have hq : (0 : ℝ) ≤ (I.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (s21Unit_pos p one_pos 0 g).le
  have h2 : X.gain * I.card * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g ≤
      (1 - Real.exp (-(p.ξ.1 * c₀))) * a / C * I.card * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g := by
    have := mul_le_mul_of_nonneg_right hgain hq
    calc X.gain * I.card * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g
        = X.gain * ((I.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g) := by ring
      _ ≤ (1 - Real.exp (-(p.ξ.1 * c₀))) * a / C *
          ((I.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g) := this
      _ = _ := by ring
  linarith

/-- **`T21R5cFieldInputs`' insertion clause, `hgainI` part, on the repaired bin data**, with the
quantifiers of `T21R5cFieldInputs` (`ε ∈ (0, εS)`, menu pairs, bins, fields, visited sets,
nonempty monochromatic subsets). The exceptional set is not needed. -/
theorem t21r5sa_hgainI_clause (p : Parameters) (Ecan Dcomp : Rule p)
    (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → T21R5cFieldData p.d)
    {C AH κ lam bexp ℓ₀ ρm r₁ r₂ a ρ₁ ρ₂ c₀ εS : ℝ} {m : ℕ} {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ)
    (hC : 0 < C) (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀) (hρ₁ : 1 / 2 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (hρ₂ : ρ₂ ≤ 3) (hm : 8 * ρ₂ < m + 1) (hεS1 : εS ≤ 1) (hεS : (ρ₂ + 1 / 2) * εS ≤ 2 * ρm)
    (hwork : ∀ ε ∈ Ioo 0 εS, ∀ g,
      T21R5SaWorkCross p (Ecan g).toExtMetric g (Work g) a ρ₁ ρ₂ (Jf ε))
    (hX : ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      (∀ G, (X ε e b).Dm G = (Dcomp G).toExtMetric) ∧
      (X ε e b).K = cappedConstraint (0 : Space p.d) 1 ∧
      (∀ G, (X ε e b).K₁f G = s21EndpointSet (Ecan G).toExtMetric V₁ U₁
        (HigherDimLFPP.ratPt e.1) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).K₂f G = s21EndpointSet (Ecan G).toExtMetric V₂ U₂
        (HigherDimLFPP.ratPt e.2) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).Sf G = s21Unit p 1 0 G) ∧ (X ε e b).ξ = p.ξ.1 ∧
      (X ε e b).col = t21r5cGridCol p.d m ((64 : ℝ) ^ b.2 / 4) ∧
      T21R5SaProfileGeom p.d (X ε e b).f (X ε e b).R m b ρ₁ ρ₂ c₀
        (t21r5saZone p.d r₁ r₂ ((64 : ℝ) ^ b.2)) ∧
      (X ε e b).gain ≤ (1 - Real.exp (-(p.ξ.1 * c₀))) * a / C) :
    ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      ∀ g (V : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b →
        T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b V →
        ∀ I ⊆ V, I.Nonempty → (∃ c, ∀ x ∈ I, (X ε e b).col x = c) →
          (s21DiscountedDist ((X ε e b).Dm g) (X ε e b).ξ (X ε e b).f (X ε e b).K
              ((X ε e b).K₁f g) ((X ε e b).K₂f g) I).toReal ≤
            (s21SetDist ((X ε e b).Dm g) (X ε e b).K ((X ε e b).K₁f g)
              ((X ε e b).K₂f g)).toReal -
              (X ε e b).gain * I.card * (2 : ℝ)⁻¹ ^ b.1 * (X ε e b).Sf g := by
  intro ε hε e he b hb g V hVU hbin I hIV _ hmono
  obtain ⟨hDm, hK, hK₁, hK₂, hSf, hξ, hcol, hgeom, hgain⟩ := hX ε hε e he b hb
  exact t21r5sa_hgainI p Ecan Dcomp (X ε e b) hC ha hc₀ hρ₁ hρ₁₂ hρ₂ hm hε hεS1 hεS hb hDm hK
    hK₁ hK₂ hSf hξ hcol hgeom hgain g (Work g) (hwork ε hε g) V hVU hbin I hIV hmono

/-- **`hgainI` with the crossing bound carried by the bin data** (the alternative to building it
into `Work`): the premise is the repaired bin data together with the crossing bound of the working
labels at that field. The producer `t21r5c_visited_bin_data` has `S21UpperEnv … Work` at the field,
which gives the crossing bound at `(ρ₁, ρ₂) = (1/2, 3)` (`t21r5sa_workCross_of_upperEnv`), so this
premise is suppliable for an arbitrary working field `Work`. -/
theorem t21r5sa_hgainI_clauseE (p : Parameters) (Ecan Dcomp : Rule p)
    (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → T21R5cFieldData p.d)
    {C AH κ lam bexp ℓ₀ ρm r₁ r₂ a ρ₁ ρ₂ c₀ εS : ℝ} {m : ℕ} {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ)
    (hC : 0 < C) (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀) (hρ₁ : 1 / 2 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (hρ₂ : ρ₂ ≤ 3) (hm : 8 * ρ₂ < m + 1) (hεS1 : εS ≤ 1) (hεS : (ρ₂ + 1 / 2) * εS ≤ 2 * ρm)
    (hX : ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      (∀ G, (X ε e b).Dm G = (Dcomp G).toExtMetric) ∧
      (X ε e b).K = cappedConstraint (0 : Space p.d) 1 ∧
      (∀ G, (X ε e b).K₁f G = s21EndpointSet (Ecan G).toExtMetric V₁ U₁
        (HigherDimLFPP.ratPt e.1) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).K₂f G = s21EndpointSet (Ecan G).toExtMetric V₂ U₂
        (HigherDimLFPP.ratPt e.2) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).Sf G = s21Unit p 1 0 G) ∧ (X ε e b).ξ = p.ξ.1 ∧
      (X ε e b).col = t21r5cGridCol p.d m ((64 : ℝ) ^ b.2 / 4) ∧
      T21R5SaProfileGeom p.d (X ε e b).f (X ε e b).R m b ρ₁ ρ₂ c₀
        (t21r5saZone p.d r₁ r₂ ((64 : ℝ) ^ b.2)) ∧
      (X ε e b).gain ≤ (1 - Real.exp (-(p.ξ.1 * c₀))) * a / C) :
    ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      ∀ g (V : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b →
        T21R5SaWorkCross p (Ecan g).toExtMetric g (Work g) a ρ₁ ρ₂ (Jf ε) ∧
        T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b V →
        ∀ I ⊆ V, I.Nonempty → (∃ c, ∀ x ∈ I, (X ε e b).col x = c) →
          (s21DiscountedDist ((X ε e b).Dm g) (X ε e b).ξ (X ε e b).f (X ε e b).K
              ((X ε e b).K₁f g) ((X ε e b).K₂f g) I).toReal ≤
            (s21SetDist ((X ε e b).Dm g) (X ε e b).K ((X ε e b).K₁f g)
              ((X ε e b).K₂f g)).toReal -
              (X ε e b).gain * I.card * (2 : ℝ)⁻¹ ^ b.1 * (X ε e b).Sf g := by
  intro ε hε e he b hb g V hVU hbin I hIV _ hmono
  obtain ⟨hDm, hK, hK₁, hK₂, hSf, hξ, hcol, hgeom, hgain⟩ := hX ε hε e he b hb
  exact t21r5sa_hgainI p Ecan Dcomp (X ε e b) hC ha hc₀ hρ₁ hρ₁₂ hρ₂ hm hε hεS1 hεS hb hDm hK
    hK₁ hK₂ hSf hξ hcol hgeom hgain g (Work g) hbin.1 V hVU hbin.2 I hIV hmono

/-! ### The repair is what the transfer builds -/

/-- **The transfer's geodesic is the set minimizer** (evidence for the repair): verbatim
`t21r5_visited_mass_of_menu_data_shell` (`S21/T21R5.lean`), whose curve is
`s21_exists_unitSpeed_setGeodesic`'s, with the conjunct `L = D[K](K₁,K₂)` and the middle-shell
location `r₁ < ‖P t‖ < r₂` of each label's good time kept instead of dropped. The proof is the
original one; only the final `refine` and the last `exact` record `hL` and `hmid`. -/
theorem t21r5sa_visited_mass_of_menu_data_shellM {d : ℕ} (A : LSCMetric (Space d))
    (B : ExtMetric (Space d)) (s : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop)
    {R C S δ ℓ₀ ℓ₁ ℓ' AH ρ r₁ r₂ : ℝ} (J : Set ℤ) (hC : 0 < C) (hS : 0 < S) (hAH : 0 < AH)
    (hℓ₀ : 0 < ℓ₀) (hδ0 : 0 ≤ δ) (hδ : 320 * δ ≤ C * ℓ₁) (hℓ'₀ : ℓ' ≤ ℓ₀) (hℓ'₁ : ℓ' ≤ 2 * ℓ₁)
    (hr : r₁ < r₂) (hρR : 0 ≤ ρ * R)
    {K₁ K₂ : Set (Space d)} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hK₁K : K₁ ⊆ cappedConstraint 0 R) (hK₂K : K₂ ⊆ cappedConstraint 0 R)
    (hK₁r : ∀ x ∈ K₁, cubicalRadius (x - 0) + 2 * ρ * R < r₁)
    (hK₂r : ∀ x ∈ K₂, r₂ + 2 * ρ * R < cubicalRadius (x - 0))
    (hcross : ∀ x y : Space d, cubicalRadius (x - 0) ≤ r₁ → r₂ ≤ cubicalRadius (y - 0) →
      ENNReal.ofReal (ℓ₁ * S) ≤ A.toExtMetric (x, y))
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A.toExtMetric (x, y))
    (hlow : ENNReal.ofReal (ℓ₀ * S) ≤ s21SetDist A.toExtMetric (cappedConstraint 0 R) K₁ K₂)
    (hup : s21SetDist A.toExtMetric (cappedConstraint 0 R) K₁ K₂ ≤ ENNReal.ofReal (AH * S))
    (hdisp : ENNReal.ofReal (C * (s21SetDist A.toExtMetric (cappedConstraint 0 R) K₁ K₂).toReal -
      δ * S) ≤ s21SetDist B (cappedConstraint 0 R) K₁ K₂)
    (hvis : T21R5VisitedMassPropertyShell A.toExtMetric B s Work R C AH J (AH * S) ρ) :
    ∃ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R), ℓ' * S ≤ L ∧ L ≤ AH * S ∧
      L = (s21SetDist A.toExtMetric (cappedConstraint 0 R) K₁ K₂).toReal ∧
      (Q 0 : Space d) ∈ K₁ ∧ (Q L : Space d) ∈ K₂ ∧
      ConstrainedGeodesic A.toExtMetric (cappedConstraint 0 R) Q 0 L ∧
      HasUnitSpeedOn (A.toExtMetric.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) ∧
      ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) ∧
      ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
        (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
          Disjoint (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2))
              (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2)))
            (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2))
              (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
        7 * (ℓ' * S) / (48 * AH) < ∑ i ∈ F, s ((64 : ℝ) ^ i.1) i.2 ∧
        (∀ i ∈ F, ∃ t ∈ Icc 0 L,
          S21GoodTime B (cappedConstraint (0 : Space d) R) Q L C (C / 2) t ∧
          2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) ∧
          2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q L : Space d)) ∧
          r₁ < cubicalRadius ((Q t : Space d) - 0) ∧ cubicalRadius ((Q t : Space d) - 0) < r₂ ∧
          cubicalRadius ((Q t : Space d) - i.2) < (64 : ℝ) ^ i.1 / 2) := by
  set K := cappedConstraint (0 : Space d) R with hKdef
  set Ld := s21SetDist A.toExtMetric K K₁ K₂ with hLd
  have hfin : Ld < ⊤ := hup.trans_lt ENNReal.ofReal_lt_top
  have hLlow : ℓ₀ * S ≤ Ld.toReal := by
    have := ENNReal.toReal_mono hfin.ne hlow
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hLup : Ld.toReal ≤ AH * S := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hLpos : 0 < Ld.toReal := lt_of_lt_of_le (mul_pos hℓ₀ hS) hLlow
  obtain ⟨Q, hQ0, hQL, hgeo, hunit, hcont⟩ := s21_exists_unitSpeed_setGeodesic A
    (s21_cappedConstraint_isCompact R) hK₁ hK₂ hK₁K hK₂K hfin hLpos
  set L := Ld.toReal with hL
  -- near-maximality of the minimizer
  have hfinB : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, B.internal K (Q x, Q y) ≠ ⊤ :=
    fun x hx y hy => s21_subarc_internal_ne_top A.toExtMetric B K Q hC hcomp hgeo.1 hunit hx hy
  have hnear : C * L - δ * S ≤ (B.internal K (Q 0, Q L)).toReal := by
    have h1 : s21SetDist B K K₁ K₂ ≤ B.internal K (Q 0, Q L) :=
      (iInf₂_le _ hQ0).trans (iInf₂_le _ hQL)
    have h2 := ENNReal.toReal_mono (hfinB 0 ⟨le_rfl, hLpos.le⟩ L ⟨hLpos.le, le_rfl⟩)
      (hdisp.trans h1)
    have h3 : C * L - δ * S ≤ (ENNReal.ofReal (C * L - δ * S)).toReal := by
      rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
    exact h3.trans h2
  have hBad := badTimes_volume_le_of_unitSpeed A.toExtMetric B K Q hC (by positivity : 0 ≤ δ * S)
    (by positivity : (0 : ℝ) < C / 2) hcomp hgeo.1 hunit hnear
  -- the crossing interval of the middle shell
  have e0 := hK₁r _ hQ0
  have eL := hK₂r _ hQL
  obtain ⟨a, b, ha, hab, hb, hfa, hfb, hmid⟩ := t21r5_crossing_interval
    (fun t => (Q t : Space d)) hLpos.le hcont hr (by linarith) (by linarith)
  have hba : ℓ₁ * S ≤ b - a := by
    have hint := s21_subarc_internal_le A.toExtMetric A.toExtMetric K Q (C := 1) one_pos
      (fun x y => by rw [ENNReal.ofReal_one, one_mul]) hgeo.1 hunit ha hab.le hb
    have hle : ENNReal.ofReal (ℓ₁ * S) ≤ ENNReal.ofReal (1 * (b - a)) :=
      (hcross _ _ hfa hfb).trans ((A.toExtMetric.le_internal K _).trans hint)
    have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle
    linarith
  have hBad' : volume {t | ¬ S21GoodTime B K Q L C (C / 2) t} ≤
      ENNReal.ofReal ((b - a) / 16) := by
    refine (measure_mono fun t ht => ?_).trans (hBad.trans (ENNReal.ofReal_le_ofReal ?_))
    · by_contra hb
      exact ht (s21_goodTime_of_not_bad B K Q hfinB hb)
    · rw [div_le_iff₀ (by positivity)]
      have h1 : 320 * δ * S ≤ C * ℓ₁ * S := mul_le_mul_of_nonneg_right hδ hS.le
      have h2 : C * (ℓ₁ * S) ≤ C * (b - a) := mul_le_mul_of_nonneg_left hba hC.le
      nlinarith
  have hfar : ∀ t ∈ Ioo a b, 2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) ∧
      2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q L : Space d)) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hmid t ht
    constructor
    · have h := s21_cubicalRadius_sub_le' ((Q t : Space d) - (Q 0 : Space d))
        (-((Q 0 : Space d) - 0))
      rw [s21_cubicalRadius_neg, show (Q t : Space d) - (Q 0 : Space d) - -((Q 0 : Space d) - 0) =
        (Q t : Space d) - 0 by abel] at h
      linarith
    · have h := s21_cubicalRadius_sub_le' ((Q t : Space d) - 0)
        ((Q t : Space d) - (Q L : Space d))
      rw [show (Q t : Space d) - 0 - ((Q t : Space d) - (Q L : Space d)) = (Q L : Space d) - 0 by
        abel] at h
      linarith
  obtain ⟨F, hF1, hF2, hF3, hF4⟩ := hvis hcomp L a b Q hLpos hLup ha hab hb hgeo hunit hcont
    hBad' (fun t ht => ⟨(hfar t ht).1.le, (hfar t ht).2.le⟩)
  refine ⟨L, Q, ?_, hLup, hL, hQ0, hQL, hgeo, hunit, hcont, F, hF1, hF2, ?_, fun i hi => ?_⟩
  · have := mul_le_mul_of_nonneg_right hℓ'₀ hS.le
    linarith
  · refine lt_of_le_of_lt ?_ hF3
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ℓ' * S ≤ 2 * (b - a) := by
      have := mul_le_mul_of_nonneg_right hℓ'₁ hS.le
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 7 * (24 * AH))
    nlinarith
  · obtain ⟨t, ht, hg, hz⟩ := hF4 i hi
    exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hg, (hfar t ht).1, (hfar t ht).2,
      (hmid t ht).1, (hmid t ht).2, hz⟩

end PositiveQMetric

#print axioms PositiveQMetric.t21r5sa_sep
#print axioms PositiveQMetric.t21r5sa_crossing
#print axioms PositiveQMetric.t21r5sa_workCross_of_upperEnv
#print axioms PositiveQMetric.t21r5sa_workCross_refine
#print axioms PositiveQMetric.t21r5sa_upperEnv_refine
#print axioms PositiveQMetric.t21r5sa_binData_of_binDataM
#print axioms PositiveQMetric.t21r5sa_unit_lower
#print axioms PositiveQMetric.t21r5sa_gain_path
#print axioms PositiveQMetric.t21r5sa_gain_of_binData
#print axioms PositiveQMetric.t21r5sa_gain_of_binDataM
#print axioms PositiveQMetric.t21r5sa_bin_scale_le
#print axioms PositiveQMetric.t21r5sa_hgainI
#print axioms PositiveQMetric.t21r5sa_hgainI_clause
#print axioms PositiveQMetric.t21r5sa_hgainI_clauseE
#print axioms PositiveQMetric.t21r5sa_visited_mass_of_menu_data_shellM
