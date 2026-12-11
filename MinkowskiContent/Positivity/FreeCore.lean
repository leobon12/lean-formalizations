import MinkowskiContent.Cube.Defs
import MinkowskiContent.Coarse.CoverBorel
import MinkowskiContent.Endgame.CoverNum
import LQGMetric.Metric.InternalOps
import HigherDimLQGMetric.Sharp.ScaledMetric

/-!
# Strict positivity (packet MA-7): free cores, deterministic facts (blueprint A §A13.8 (a)–(d))

For a closed cube `C = cube a s` (`s > 0`) with interior `openCube a s` and open triple `3C = tripleCube a s`, and a
continuous metric `D`, MA-2's free core is `core_ε(C) = {x ∈ C : D(x, ∂C) > ε}` and `F_ε(C; D) = N_ε(core; D)`
(`fcount D a s ε`, ambient closed balls). This file proves, for length metrics:

* (a) **locality**: a closed `ε`-ball centred anywhere and meeting the core has its centre in `int C`, and there `D`
  agrees with every internal metric `D^V`, `V ⊇ int C` open (`mem_openCube_of_mem_freeCore`); hence
  `F_ε(C; D) = N_ε(core; D^{3C})` with centres in `3C` (`fcount_eq_coverCount`), `D(x, ∂C) = inf_{y ∈ ∂C} D^{3C}(x, y)`
  for `x ∈ C` (`infEDist_frontier_eq_iInf_internal`), so `F_ε(C; D)` only depends on `D^{3C}`
  (`fcount_eq_of_internal_eq`, with a constant factor `fcount_eq_of_internal_eq_mul`);
* (b) **monotonicity and scaling**: `D₁ ≤ D₂ ⇒ F_ε(C; D₁) ≤ F_ε(C; D₂)` (`fcount_mono`), `F_ε(C; cD) = F_{ε/c}(C; D)`
  (`fcount_smul`), antitone in `ε`, finite for `ε > 0`;
* (c) **superadditivity** over the `m`-adic children (`sum_fcount_children_le`), so `ψ_ε(C) = F_ε(C) − Σ F_ε(C') ≥ 0`;
* (d) **vanishing and the telescope**: cores of small cubes are empty (`exists_fcount_eq_zero`), and
  `F_ε(C) = Σ_{n<N} Σ_{C' ∈ 𝒟_n(C)} ψ_ε(C') + Σ_{C'' ∈ 𝒟_N(C)} F_ε(C'')` (`fcount_eq_sum_psiC`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Positivity

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Coarse (freeCore freeCoreNum coverCount)
open MinkowskiContent.Boundary (descIdx descCorner)

variable {d : ℕ}

/-! ## Topology of cubes -/

theorem isClosed_cube (a : Fin d → ℝ) (s : ℝ) : IsClosed (cube a s) := (Scale.isCompact_cube a s).isClosed

theorem openCube_subset_cube (a : Fin d → ℝ) (s : ℝ) : openCube a s ⊆ cube a s :=
  fun _ hx i => ⟨(hx i).1.le, (hx i).2.le⟩

/-- `int (cube a s) = openCube a s`. -/
theorem interior_cube (a : Fin d → ℝ) (s : ℝ) : interior (cube a s) = openCube a s := by
  rw [Scale.cube_eq_preimage, Scale.openCube_eq_preimage]
  have := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.preimage_interior
    (Set.univ.pi fun i => Icc (a i) (a i + s))
  change _ = (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹' _
  change interior ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹' _) = _
  rw [← this, interior_pi_set finite_univ]
  simp only [interior_Icc]

/-- `closure (openCube a s) = cube a s` for `s > 0`. -/
theorem closure_openCube (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) : closure (openCube a s) = cube a s := by
  rw [Scale.cube_eq_preimage, Scale.openCube_eq_preimage]
  have := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.preimage_closure
    (Set.univ.pi fun i => Ioo (a i) (a i + s))
  change closure ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹' _) =
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹' _
  rw [← this, closure_pi_set]
  congr 2
  funext i
  exact closure_Ioo (by linarith)

theorem frontier_cube_eq (a : Fin d → ℝ) (s : ℝ) : frontier (cube a s) = cube a s \ openCube a s := by
  rw [(isClosed_cube a s).frontier_eq, interior_cube]

theorem frontier_openCube {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) :
    frontier (openCube a s) = frontier (cube a s) := by
  rw [frontier_cube_eq, frontier, closure_openCube a hs, (Scale.isOpen_openCube a s).interior_eq]

theorem openCube_subset_tripleCube {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) : openCube a s ⊆ tripleCube a s :=
  (openCube_subset_cube a s).trans (Scale.cube_subset_tripleCube hs)

theorem frontier_cube_subset_tripleCube {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) :
    frontier (cube a s) ⊆ tripleCube a s := by
  rw [frontier_cube_eq]; exact sdiff_subset.trans (Scale.cube_subset_tripleCube hs)

/-! ## Covering numbers of separated families -/

section Generic

variable {X : Type*} [PseudoEMetricSpace X]

/-- If no closed `ε`-ball meets both `A` and `B`, covering numbers add. -/
theorem add_le_externalCoveringNumber_union_of {ε : ℝ≥0} {A B : Set X}
    (hsep : ∀ c : X, ∀ x ∈ A, ∀ y ∈ B, edist x c ≤ ε → edist y c ≤ ε → False) :
    externalCoveringNumber ε A + externalCoveringNumber ε B ≤ externalCoveringNumber ε (A ∪ B) := by
  refine le_iInf₂ fun N hN => ?_
  let NA : Set X := {c | c ∈ N ∧ ∃ x ∈ A, edist x c ≤ ε}
  let NB : Set X := {c | c ∈ N ∧ ∃ y ∈ B, edist y c ≤ ε}
  have hA : IsCover ε A NA := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := hN (Or.inl hx)
    exact ⟨c, ⟨hc, x, hx, hxc⟩, hxc⟩
  have hB : IsCover ε B NB := fun y hy => by
    obtain ⟨c, hc, hyc⟩ := hN (Or.inr hy)
    exact ⟨c, ⟨hc, y, hy, hyc⟩, hyc⟩
  have hdisj : Disjoint NA NB := by
    rw [Set.disjoint_left]
    rintro c ⟨-, x, hx, hxc⟩ ⟨-, y, hy, hyc⟩
    exact hsep c x hx y hy hxc hyc
  calc externalCoveringNumber ε A + externalCoveringNumber ε B ≤ NA.encard + NB.encard :=
        add_le_add hA.externalCoveringNumber_le_encard hB.externalCoveringNumber_le_encard
    _ = (NA ∪ NB).encard := (Set.encard_union_eq hdisj).symm
    _ ≤ N.encard := Set.encard_le_encard (Set.union_subset (fun c hc => hc.1) fun c hc => hc.1)

/-- Finite version: if no closed `ε`-ball meets two members of the family, covering numbers add. -/
theorem sum_le_externalCoveringNumber_biUnion_of {ι : Type*} {ε : ℝ≥0} (S : Finset ι) {A : ι → Set X}
    (hsep : ∀ c : X, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, edist x c ≤ ε → edist y c ≤ ε → False) :
    ∑ i ∈ S, externalCoveringNumber ε (A i) ≤ externalCoveringNumber ε (⋃ i ∈ S, A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    have hsep' : ∀ c : X, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ x ∈ A a, ∀ y ∈ A b, edist x c ≤ ε → edist y c ≤ ε →
        False := fun c a ha b hb hab => hsep c a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
    refine (add_le_add le_rfl (ih hsep')).trans (add_le_externalCoveringNumber_union_of ?_)
    intro c x hx y hy hxc hyc
    obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.1 hy
    exact hsep c i (Finset.mem_insert_self i S) j (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj)) x hx y hyj
      hxc hyc

end Generic

/-! ## The free-core count -/

/-- `F_ε(C; D)` for `C = cube a s`: the minimal number of closed `D`-balls of radius `ε` covering the free core. -/
def fcount (D : ContMetric d) (a : Fin d → ℝ) (s ε : ℝ) : ℕ∞ := freeCoreNum D ε (cube a s)

theorem freeCore_subset_openCube (D : ContMetric d) (ε : ℝ) (a : Fin d → ℝ) (s : ℝ) :
    freeCore D ε (cube a s) ⊆ openCube a s := by
  intro x hx
  rw [Coarse.freeCore_eq, interior_cube] at hx
  exact hx.1

/-- **(a) Locality.** A closed `ε`-ball meeting the free core has its centre in `int C`, and on it `D = D^V` for every
open `V ⊇ int C`. -/
theorem mem_openCube_of_mem_freeCore {D : ContMetric d} (hD : D.IsLength) {a : Fin d → ℝ} {s ε : ℝ} (hs : 0 < s)
    {x c : Rd d} (hx : x ∈ freeCore D ε (cube a s)) (hxc : ENNReal.ofReal (D.1 (x, c)) ≤ ENNReal.ofReal ε) :
    c ∈ openCube a s ∧ ∀ V : Set (Rd d), IsOpen V → openCube a s ⊆ V →
      D.internal V x c = ENNReal.ofReal (D.1 (x, c)) := by
  have hxo := freeCore_subset_openCube D ε a s hx
  have hlt : edist (D.pt x) (D.pt c) < Metric.infEDist (D.pt x) (D.pt '' frontier (openCube a s)) := by
    rw [ContMetric.edist_pt, frontier_openCube hs]
    exact hxc.trans_lt hx.2
  obtain ⟨hco, hint⟩ := ContMetric.internal_eq_of_lt_infEDist_frontier hD (Scale.isOpen_openCube a s) hxo hlt
  rw [ContMetric.edist_pt] at hint
  refine ⟨hco, fun V _ hV => le_antisymm ?_ (ContMetric.ofReal_le_internal D V x c)⟩
  rw [← hint]
  exact ContMetric.internal_anti D hV x c

/-- `F_ε(C; D) = N_ε(core; D^{3C})` with centres in `3C` (length metrics). -/
theorem fcount_eq_coverCount {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (ε : ℝ) :
    fcount D a s ε = coverCount (tripleCube a s) (freeCore D ε (cube a s)) (D.internal (tripleCube a s))
      (ENNReal.ofReal ε) := by
  rw [fcount, freeCoreNum, Coarse.coverNum_eq_coverCount]
  apply le_antisymm
  · refine le_iInf₂ fun S _ => le_iInf fun hS => ?_
    refine Coarse.coverCount_le_encard (subset_univ S) fun x hx => ?_
    obtain ⟨c, hc, hxc⟩ := hS x hx
    exact ⟨c, hc, (ContMetric.ofReal_le_internal D _ x c).trans hxc⟩
  · refine le_iInf₂ fun S _ => le_iInf fun hS => ?_
    refine (Coarse.coverCount_le_encard (S := S ∩ openCube a s)
      (inter_subset_right.trans (openCube_subset_tripleCube hs)) fun x hx => ?_).trans
        (Set.encard_le_encard inter_subset_left)
    obtain ⟨c, hc, hxc⟩ := hS x hx
    obtain ⟨hco, hint⟩ := mem_openCube_of_mem_freeCore hD hs hx hxc
    exact ⟨c, ⟨hc, hco⟩, by rw [hint _ (Scale.isOpen_tripleCube a s) (openCube_subset_tripleCube hs)]; exact hxc⟩

/-- `D(x, ∂C) = inf_{y ∈ ∂C} D^{3C}(x, y)` for `x ∈ C` (length metrics): a near-minimal path stopped at its first
exit from `int C` stays in `C ⊆ 3C`. -/
theorem infEDist_frontier_eq_iInf_internal {D : ContMetric d} (hD : D.IsLength) {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s)
    {x : Rd d} (hx : x ∈ cube a s) :
    Metric.infEDist (D.pt x) (D.pt '' frontier (cube a s)) =
      ⨅ y ∈ frontier (cube a s), D.internal (tripleCube a s) x y := by
  apply le_antisymm
  · refine le_iInf₂ fun y hy => ?_
    refine (Metric.infEDist_le_edist_of_mem (mem_image_of_mem D.pt hy)).trans ?_
    rw [ContMetric.edist_pt]
    exact ContMetric.ofReal_le_internal D _ x y
  · refine Metric.le_infEDist.2 fun w hw => ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨y₀, hy₀, rfl⟩ := hw
    by_cases hxo : x ∈ openCube a s
    · obtain ⟨γ, hγ⟩ := hD (D.pt x) (D.pt y₀) η (by exact_mod_cast hη)
      rw [ENNReal.ofReal_coe_nnreal] at hγ
      set P : ℝ → D.Space := ⇑γ.extend with hPdef
      have hPc : Continuous P := γ.continuous_extend
      have hA : IsClosed (D.pt '' openCube a s)ᶜ := (D.isOpen_image_pt (Scale.isOpen_openCube a s)).isClosed_compl
      have hy₀o : y₀ ∉ openCube a s := by
        rw [frontier_cube_eq] at hy₀; exact hy₀.2
      have h1 : P 1 ∈ (D.pt '' openCube a s)ᶜ := by
        rw [hPdef, Path.extend_one]
        exact fun h => hy₀o (D.mem_image_pt.1 h)
      obtain ⟨s₀, hs₀, hs₀A, hbefore⟩ :=
        LQGMetric.MetricGeometry.exists_first_hit hPc.continuousOn hA ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
      have hP0 : P 0 = D.pt x := Path.extend_zero γ
      have hin : ∀ t ∈ Ico 0 s₀, P t ∈ D.pt '' openCube a s := fun t ht => not_not.1 (hbefore t ht)
      have hs0pos : 0 < s₀ := by
        rcases hs₀.1.eq_or_lt with h | h
        · exfalso; rw [← h, hP0] at hs₀A; exact hs₀A (mem_image_of_mem D.pt hxo)
        · exact h
      -- the hitting point lies on `∂C`
      have hcl : P s₀ ∈ closure (D.pt '' openCube a s) := by
        have hne : (𝓝[Ico 0 s₀] s₀).NeBot := right_nhdsWithin_Ico_neBot hs0pos
        exact mem_closure_of_tendsto ((hPc.tendsto s₀).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall hin)
      rw [← D.image_pt_closure, closure_openCube a hs] at hcl
      have hfr : D.unpt (P s₀) ∈ frontier (cube a s) := by
        rw [frontier_cube_eq]
        refine ⟨D.mem_image_pt.1 hcl, fun h => hs₀A ?_⟩
        exact ⟨D.unpt (P s₀), h, rfl⟩
      have hmaps : MapsTo P (Icc 0 s₀) (D.pt '' tripleCube a s) := by
        intro t ht
        rcases ht.2.lt_or_eq with h | h
        · obtain ⟨z, hz, hzP⟩ := hin t ⟨ht.1, h⟩
          exact ⟨z, openCube_subset_tripleCube hs hz, hzP⟩
        · rw [h]
          obtain ⟨z, hz, hzP⟩ := hcl
          exact ⟨z, Scale.cube_subset_tripleCube hs hz, hzP⟩
      have hint := LQGMetric.MetricGeometry.internalEDist_le_curveLength hs0pos.le hPc.continuousOn hmaps
      rw [hP0] at hint
      calc ⨅ y ∈ frontier (cube a s), D.internal (tripleCube a s) x y
          ≤ D.internal (tripleCube a s) x (D.unpt (P s₀)) := iInf₂_le _ hfr
        _ = LQGMetric.MetricGeometry.internalEDist (D.pt '' tripleCube a s) (D.pt x) (P s₀) := rfl
        _ ≤ LQGMetric.MetricGeometry.curveLength P 0 s₀ := hint
        _ ≤ LQGMetric.MetricGeometry.pathLength γ :=
            LQGMetric.MetricGeometry.curveLength_mono P le_rfl hs₀.2
        _ ≤ edist (D.pt x) (D.pt y₀) + η := hγ
    · have hxf : x ∈ frontier (cube a s) := by rw [frontier_cube_eq]; exact ⟨hx, hxo⟩
      calc ⨅ y ∈ frontier (cube a s), D.internal (tripleCube a s) x y ≤ D.internal (tripleCube a s) x x :=
            iInf₂_le _ hxf
        _ = 0 := D.internal_self (Scale.cube_subset_tripleCube hs hx)
        _ ≤ _ := zero_le

/-- The core through the internal metric of the triple. -/
theorem mem_freeCore_iff_internal {D : ContMetric d} (hD : D.IsLength) {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s)
    (ε : ℝ) (x : Rd d) :
    x ∈ freeCore D ε (cube a s) ↔
      x ∈ cube a s ∧ ENNReal.ofReal ε < ⨅ y ∈ frontier (cube a s), D.internal (tripleCube a s) x y := by
  constructor
  · rintro ⟨hx, hlt⟩
    exact ⟨hx, by rwa [← infEDist_frontier_eq_iInf_internal hD hs hx]⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨hx, by rwa [infEDist_frontier_eq_iInf_internal hD hs hx]⟩

/-- **Locality**: `F_ε(C; D)` only depends on `D^{3C}`. -/
theorem fcount_eq_of_internal_eq {D₁ D₂ : ContMetric d} (hD₁ : D₁.IsLength) (hD₂ : D₂.IsLength) {a : Fin d → ℝ}
    {s : ℝ} (hs : 0 < s)
    (h : ∀ u ∈ tripleCube a s, ∀ v ∈ tripleCube a s, D₁.internal (tripleCube a s) u v = D₂.internal (tripleCube a s) u v)
    (ε : ℝ) : fcount D₁ a s ε = fcount D₂ a s ε := by
  have hcore : freeCore D₁ ε (cube a s) = freeCore D₂ ε (cube a s) := by
    ext x
    rw [mem_freeCore_iff_internal hD₁ hs, mem_freeCore_iff_internal hD₂ hs]
    refine and_congr_right fun hx => ?_
    have : ⨅ y ∈ frontier (cube a s), D₁.internal (tripleCube a s) x y =
        ⨅ y ∈ frontier (cube a s), D₂.internal (tripleCube a s) x y :=
      iInf_congr fun y => iInf_congr fun hy =>
        h x (Scale.cube_subset_tripleCube hs hx) y (frontier_cube_subset_tripleCube hs hy)
    rw [this]
  rw [fcount_eq_coverCount hD₁ a hs, fcount_eq_coverCount hD₂ a hs, hcore]
  unfold coverCount
  refine iInf_congr fun S => iInf_congr fun hS => iInf_congr_Prop ?_ fun _ => rfl
  refine forall₂_congr fun x hx => exists_congr fun c => and_congr_right fun hc => ?_
  rw [h x (freeCore_subset_openCube D₂ ε a s hx |> openCube_subset_tripleCube hs) c (hS hc)]

/-! ## (b) Monotonicity, scaling, radius -/

/-- `D ↦ N_ε(A; D)` is monotone. -/
theorem coverNum_mono_metric {D₁ D₂ : ContMetric d} (h : ∀ x y, D₁.1 (x, y) ≤ D₂.1 (x, y)) (ε : ℝ)
    (A : Set (Rd d)) : coverNum D₁ ε A ≤ coverNum D₂ ε A := by
  rw [Coarse.coverNum_eq_coverCount, Coarse.coverNum_eq_coverCount]
  refine le_iInf₂ fun S hSU => le_iInf fun hS => Coarse.coverCount_le_encard hSU fun x hx => ?_
  obtain ⟨c, hc, hxc⟩ := hS x hx
  exact ⟨c, hc, (ENNReal.ofReal_le_ofReal (h x c)).trans hxc⟩

/-- `D ↦ D(x, ∂C)` is monotone. -/
theorem infEDist_pt_mono {D₁ D₂ : ContMetric d} (h : ∀ x y, D₁.1 (x, y) ≤ D₂.1 (x, y)) (x : Rd d)
    (S : Set (Rd d)) : Metric.infEDist (D₁.pt x) (D₁.pt '' S) ≤ Metric.infEDist (D₂.pt x) (D₂.pt '' S) := by
  rw [Coarse.infEDist_pt_image, Coarse.infEDist_pt_image]
  exact iInf_mono fun y => ENNReal.ofReal_le_ofReal (h x y)

theorem freeCore_mono_metric {D₁ D₂ : ContMetric d} (h : ∀ x y, D₁.1 (x, y) ≤ D₂.1 (x, y)) (ε : ℝ)
    (C : Set (Rd d)) : freeCore D₁ ε C ⊆ freeCore D₂ ε C :=
  fun x hx => ⟨hx.1, hx.2.trans_le (infEDist_pt_mono h x _)⟩

/-- **(b) Monotonicity**: `D₁ ≤ D₂ ⇒ F_ε(C; D₁) ≤ F_ε(C; D₂)`. -/
theorem fcount_mono {D₁ D₂ : ContMetric d} (h : ∀ x y, D₁.1 (x, y) ≤ D₂.1 (x, y)) (a : Fin d → ℝ) (s ε : ℝ) :
    fcount D₁ a s ε ≤ fcount D₂ a s ε :=
  (Endgame.coverNum_mono_set D₁ ε (freeCore_mono_metric h ε _)).trans (coverNum_mono_metric h ε _)

theorem freeCore_anti {D : ContMetric d} {ε ε' : ℝ} (h : ε ≤ ε') (C : Set (Rd d)) :
    freeCore D ε' C ⊆ freeCore D ε C :=
  fun _ hx => ⟨hx.1, (ENNReal.ofReal_le_ofReal h).trans_lt hx.2⟩

/-- `F_ε` is antitone in `ε`. -/
theorem fcount_anti (D : ContMetric d) (a : Fin d → ℝ) (s : ℝ) {ε ε' : ℝ} (h : ε ≤ ε') :
    fcount D a s ε' ≤ fcount D a s ε :=
  (Endgame.coverNum_mono_set D ε' (freeCore_anti h _)).trans (Endgame.coverNum_anti D h _)

/-- `F_ε(C; D) ≤ N_ε(C; D^{3C})`. -/
theorem fcount_le_tcount (D : ContMetric d) (a : Fin d → ℝ) (s ε : ℝ) :
    fcount D a s ε ≤ Cube.tcount D a s ε := by
  refine (Endgame.coverNum_mono_set D ε (Coarse.freeCore_subset D ε _)).trans ?_
  rw [Cube.tcount, Coarse.coverNum_eq_coverCount, Coarse.internalCoverNum_eq_coverCount]
  refine le_iInf₂ fun S _ => le_iInf fun hS => Coarse.coverCount_le_encard (subset_univ S) fun x hx => ?_
  obtain ⟨c, hc, hxc⟩ := hS x hx
  exact ⟨c, hc, (ContMetric.ofReal_le_internal D _ x c).trans hxc⟩

theorem fcount_lt_top {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    fcount D a s ε < ⊤ :=
  (fcount_le_tcount D a s ε).trans_lt (Cube.tcount_lt_top hD a hs hε)

/-- **(b) Scaling**: `F_ε(C; c D) = F_{ε/c}(C; D)`. -/
theorem fcount_smul {c : ℝ} (hc : 0 < c) (D : ContMetric d) (a : Fin d → ℝ) (s ε : ℝ) :
    fcount (D.smul c hc) a s ε = fcount D a s (ε / c) := by
  have key : ∀ t : ℝ≥0∞, ENNReal.ofReal c * t ≤ ENNReal.ofReal ε ↔ t ≤ ENNReal.ofReal (ε / c) := by
    intro t
    rw [ENNReal.ofReal_div_of_pos hc, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hc).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  have key' : ∀ t : ℝ≥0∞, ENNReal.ofReal ε < ENNReal.ofReal c * t ↔ ENNReal.ofReal (ε / c) < t := by
    intro t
    rw [← not_le, ← not_le, key]
  have hcore : freeCore (D.smul c hc) ε (cube a s) = freeCore D (ε / c) (cube a s) := by
    ext x
    simp only [freeCore, mem_ofPred_eq, Coarse.infEDist_pt_image, ContMetric.smul_apply]
    refine and_congr_right fun _ => ?_
    have e : (⨅ y : frontier (cube a s), ENNReal.ofReal (c * D.1 (x, y))) =
        ENNReal.ofReal c * ⨅ y : frontier (cube a s), ENNReal.ofReal (D.1 (x, y)) := by
      rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
      exact iInf_congr fun y => ENNReal.ofReal_mul hc.le
    rw [e, key']
  rw [fcount, fcount, freeCoreNum, freeCoreNum, hcore, Coarse.coverNum_eq_coverCount,
    Coarse.coverNum_eq_coverCount]
  unfold coverCount
  refine iInf_congr fun S => iInf_congr fun _ => iInf_congr_Prop ?_ fun _ => rfl
  refine forall₂_congr fun x _ => exists_congr fun y => and_congr_right fun _ => ?_
  show ENNReal.ofReal ((D.smul c hc).1 (x, y)) ≤ ENNReal.ofReal ε ↔ ENNReal.ofReal (D.1 (x, y)) ≤ ENNReal.ofReal (ε / c)
  rw [ContMetric.smul_apply, ENNReal.ofReal_mul hc.le, key]

/-- **Locality with a constant factor**: if `D₁^{3C} = c D₂^{3C}` then `F_ε(C; D₁) = F_{ε/c}(C; D₂)`. -/
theorem fcount_eq_of_internal_eq_mul {D₁ D₂ : ContMetric d} (hD₁ : D₁.IsLength) (hD₂ : D₂.IsLength)
    {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) {c : ℝ} (hc : 0 < c)
    (h : ∀ u ∈ tripleCube a s, ∀ v ∈ tripleCube a s,
      D₁.internal (tripleCube a s) u v = ENNReal.ofReal c * D₂.internal (tripleCube a s) u v)
    (ε : ℝ) : fcount D₁ a s ε = fcount D₂ a s (ε / c) := by
  rw [← fcount_smul hc]
  exact fcount_eq_of_internal_eq hD₁ (ContMetric.isLength_smul hc hD₂) hs
    (fun u hu v hv => by rw [ContMetric.internal_smul]; exact h u hu v hv) ε

/-! ## (c) Superadditivity over the children -/

theorem openCube_child_subset (a : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm : 0 < m) {κ : Fin d → ℕ}
    (hκ : κ ∈ descIdx d m 1) : openCube (descCorner a s m 1 κ) (s / m ^ 1) ⊆ openCube a s := by
  intro x hx i
  have hκi : κ i + 1 ≤ m := by have := Cube.mem_descIdx.1 hκ i; rw [pow_one] at this; omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hκR : ((κ i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hκi
  obtain ⟨h1, h2⟩ := hx i
  simp only [descCorner, pow_one] at h1 h2
  have h3 : 0 ≤ s / m * (κ i : ℝ) := by positivity
  have h4 : s / m * (κ i : ℝ) + s / m ≤ s := by
    have e : s / m * (κ i : ℝ) + s / m = s / m * ((κ i : ℝ) + 1) := by ring
    rw [e]
    calc s / m * ((κ i : ℝ) + 1) ≤ s / m * m := mul_le_mul_of_nonneg_left hκR (by positivity)
      _ = s := div_mul_cancel₀ s hmR.ne'
  constructor <;> linarith

theorem cube_child_subset (a : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm : 0 < m) {κ : Fin d → ℕ}
    (hκ : κ ∈ descIdx d m 1) : cube (descCorner a s m 1 κ) (s / m ^ 1) ⊆ cube a s := by
  intro x hx i
  have hκi : κ i + 1 ≤ m := by have := Cube.mem_descIdx.1 hκ i; rw [pow_one] at this; omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hκR : ((κ i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hκi
  obtain ⟨h1, h2⟩ := hx i
  simp only [descCorner, pow_one] at h1 h2
  have h3 : 0 ≤ s / m * (κ i : ℝ) := by positivity
  have h4 : s / m * (κ i : ℝ) + s / m ≤ s := by
    have e : s / m * (κ i : ℝ) + s / m = s / m * ((κ i : ℝ) + 1) := by ring
    rw [e]
    calc s / m * ((κ i : ℝ) + 1) ≤ s / m * m := mul_le_mul_of_nonneg_left hκR (by positivity)
      _ = s := div_mul_cancel₀ s hmR.ne'
  constructor <;> linarith

theorem disjoint_openCube_children (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 0 < m) {κ κ' : Fin d → ℕ}
    (hκκ' : κ ≠ κ') :
    Disjoint (openCube (descCorner a s m 1 κ) (s / m ^ 1)) (openCube (descCorner a s m 1 κ') (s / m ^ 1)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hκκ'
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsm : 0 < s / m := div_pos hs hmR
  obtain ⟨h1, h2⟩ := hx i
  obtain ⟨h1', h2'⟩ := hx' i
  simp only [descCorner, pow_one] at h1 h2 h1' h2'
  rcases lt_or_gt_of_ne hi with h | h
  · have : ((κ i : ℕ) : ℝ) + 1 ≤ κ' i := by exact_mod_cast h
    nlinarith
  · have : ((κ' i : ℕ) : ℝ) + 1 ≤ κ i := by exact_mod_cast h
    nlinarith

/-- Child cores lie in the parent core: a path from `int C'` to `∂C` crosses `∂C'`. -/
theorem freeCore_child_subset {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) {m : ℕ}
    (hm : 0 < m) {κ : Fin d → ℕ} (hκ : κ ∈ descIdx d m 1) (ε : ℝ) :
    freeCore D ε (cube (descCorner a s m 1 κ) (s / m ^ 1)) ⊆ freeCore D ε (cube a s) := by
  intro x hx
  have hs' : 0 < s / (m : ℝ) ^ 1 := by positivity
  have hxo := freeCore_subset_openCube D ε _ _ hx
  refine ⟨cube_child_subset a hs.le hm hκ hx.1, hx.2.trans_le ?_⟩
  have hV := Scale.isOpen_openCube (descCorner a s m 1 κ) (s / m ^ 1)
  have h1 : Metric.infEDist (D.pt x) (D.pt '' frontier (cube (descCorner a s m 1 κ) (s / m ^ 1))) =
      Metric.infEDist (D.pt x) (D.pt '' openCube (descCorner a s m 1 κ) (s / m ^ 1))ᶜ := by
    rw [← frontier_openCube hs', D.image_pt_frontier]
    exact (LQGMetric.MetricGeometry.infEDist_compl_eq_infEDist_frontier hD (D.isOpen_image_pt hV)
      ⟨x, hxo, rfl⟩).symm
  rw [h1]
  refine Metric.infEDist_anti ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
  have hzy' : z = y := hzy
  subst hzy'
  rw [frontier_cube_eq] at hy
  exact hy.2 (openCube_child_subset a hs.le hm hκ hz)

/-- **(c) Superadditivity**: `Σ_{children} F_ε(C') ≤ F_ε(C)`. -/
theorem sum_fcount_children_le {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) {m : ℕ}
    (hm : 0 < m) (ε : ℝ) :
    ∑ κ ∈ descIdx d m 1, fcount D (descCorner a s m 1 κ) (s / m ^ 1) ε ≤ fcount D a s ε := by
  have hs' : 0 < s / (m : ℝ) ^ 1 := by positivity
  unfold fcount freeCoreNum coverNum
  refine (sum_le_externalCoveringNumber_biUnion_of (descIdx d m 1) ?_).trans ?_
  · rintro c κ hκ κ' hκ' hne _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxc hyc
    have hxc' : ENNReal.ofReal (D.1 (x, D.unpt c)) ≤ ENNReal.ofReal ε := by
      rw [← ContMetric.edist_pt, D.pt_unpt]; exact hxc
    have hyc' : ENNReal.ofReal (D.1 (y, D.unpt c)) ≤ ENNReal.ofReal ε := by
      rw [← ContMetric.edist_pt, D.pt_unpt]; exact hyc
    have h1 := (mem_openCube_of_mem_freeCore hD hs' hx hxc').1
    have h2 := (mem_openCube_of_mem_freeCore hD hs' hy hyc').1
    exact Set.disjoint_left.1 (disjoint_openCube_children a hs hm hne) h1 h2
  · refine Metric.externalCoveringNumber_mono_set ?_
    exact iUnion₂_subset fun κ hκ => image_mono (freeCore_child_subset hD a hs hm hκ ε)

/-! ## (d) Vanishing for small cubes and the telescope -/

/-- A point of a cube is within Euclidean distance `s` of the face `x_0 = a_0`. -/
theorem exists_frontier_near [NeZero d] {a : Fin d → ℝ} {s : ℝ} {x : Rd d} (hx : x ∈ cube a s) :
    ∃ y ∈ frontier (cube a s), dist x y ≤ s := by
  set i₀ : Fin d := 0
  let y : Rd d := x + (a i₀ - x i₀) • EuclideanSpace.single i₀ 1
  have hyi : ∀ i, y i = if i = i₀ then a i₀ else x i := by
    intro i
    by_cases h : i = i₀
    · subst h; simp [y]
    · simp [y, h]
  have hs : 0 ≤ s := by have := hx i₀; linarith [this.1, this.2]
  refine ⟨y, ?_, ?_⟩
  · rw [frontier_cube_eq]
    refine ⟨fun i => ?_, fun h => ?_⟩
    · rw [hyi]
      split_ifs with h
      · subst h; constructor <;> linarith
      · exact hx i
    · have := (h i₀).1
      rw [hyi] at this
      simp only [ite_true] at this
      exact lt_irrefl _ this
  · rw [dist_eq_norm]
    have e : x - y = (x i₀ - a i₀) • EuclideanSpace.single i₀ (1 : ℝ) := by
      simp only [y]; rw [sub_add_cancel_left, ← neg_smul, neg_sub]
    rw [e, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_le]
    have := hx i₀
    constructor <;> linarith [this.1, this.2]

/-- **(d) Vanishing**: for `ε > 0` and a compact `K`, free cores of small cubes inside `K` are empty. -/
theorem exists_fcount_eq_zero [NeZero d] (D : ContMetric d) {K : Set (Rd d)} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∃ s₀ > 0, ∀ (a : Fin d → ℝ) (s : ℝ), s ≤ s₀ → cube a s ⊆ K → fcount D a s ε = 0 := by
  have huc := (hK.prod hK).uniformContinuousOn_of_continuous D.continuous_apply.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc ε hε
  refine ⟨δ / 2, half_pos hδ, fun a s hs hK' => ?_⟩
  unfold fcount freeCoreNum coverNum
  rw [Metric.externalCoveringNumber_eq_zero, image_eq_empty, eq_empty_iff_forall_notMem]
  rintro x ⟨hx, hlt⟩
  obtain ⟨y, hy, hxy⟩ := exists_frontier_near hx
  have hyK : y ∈ K := hK' (by rw [frontier_cube_eq] at hy; exact hy.1)
  have hxK : x ∈ K := hK' hx
  have h1 := hδ' (x, y) ⟨hxK, hyK⟩ (x, x) ⟨hxK, hxK⟩ (by
    rw [Prod.dist_eq, dist_self, dist_comm]
    simp only [max_eq_right dist_nonneg]
    linarith)
  rw [D.apply_self, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (D.nonneg x y)] at h1
  have h2 : Metric.infEDist (D.pt x) (D.pt '' frontier (cube a s)) ≤ ENNReal.ofReal ε := by
    refine (Metric.infEDist_le_edist_of_mem (mem_image_of_mem D.pt hy)).trans ?_
    rw [ContMetric.edist_pt]
    exact ENNReal.ofReal_le_ofReal h1.le
  exact absurd hlt (not_lt.2 h2)

theorem toENNReal_finsetSum {ι : Type*} (S : Finset ι) (f : ι → ℕ∞) :
    ((∑ i ∈ S, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ S, (f i : ℝ≥0∞) :=
  map_sum ENat.toENNRealRingHom f S

/-- `ψ_ε(C) = F_ε(C) − Σ_{children} F_ε(C')` (in `[0, ∞]`; nonnegative by (c)). -/
def psiC (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s ε : ℝ) : ℝ≥0∞ :=
  (fcount D a s ε : ℝ≥0∞) - ∑ κ ∈ descIdx d m 1, (fcount D (descCorner a s m 1 κ) (s / m ^ 1) ε : ℝ≥0∞)

theorem psiC_add_sum {D : ContMetric d} (hD : D.IsLength) {m : ℕ} (hm : 0 < m) (a : Fin d → ℝ) {s : ℝ}
    (hs : 0 < s) (ε : ℝ) :
    psiC D m a s ε + ∑ κ ∈ descIdx d m 1, (fcount D (descCorner a s m 1 κ) (s / m ^ 1) ε : ℝ≥0∞) =
      fcount D a s ε := by
  refine tsub_add_cancel_of_le ?_
  have h := sum_fcount_children_le hD a hs hm ε
  have : ((∑ κ ∈ descIdx d m 1, fcount D (descCorner a s m 1 κ) (s / m ^ 1) ε : ℕ∞) : ℝ≥0∞) ≤
      (fcount D a s ε : ℝ≥0∞) := ENat.toENNReal_le.2 h
  rwa [toENNReal_finsetSum] at this

/-- **(d) The finite telescope**: `F_ε(C) = Σ_{n<N} Σ_{𝒟_n} ψ_ε + Σ_{𝒟_N} F_ε`. -/
theorem fcount_eq_sum_psiC {D : ContMetric d} (hD : D.IsLength) {m : ℕ} (hm : 0 < m) (a : Fin d → ℝ) {s : ℝ}
    (hs : 0 < s) (ε : ℝ) (N : ℕ) :
    (fcount D a s ε : ℝ≥0∞) = ∑ n ∈ Finset.range N, ∑ κ ∈ descIdx d m n, psiC D m (descCorner a s m n κ) (s / m ^ n) ε +
      ∑ κ ∈ descIdx d m N, (fcount D (descCorner a s m N κ) (s / m ^ N) ε : ℝ≥0∞) := by
  induction N with
  | zero =>
    have h0 : descIdx d m 0 = {fun _ => 0} := by
      ext κ; simp only [Cube.mem_descIdx, pow_zero, Nat.lt_one_iff, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h i => by rw [h]⟩
    rw [h0, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty, zero_add]
    have : descCorner a s m 0 (fun _ => 0) = a := by funext i; simp [descCorner]
    rw [this, pow_zero, div_one]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Cube.sum_descIdx_succ hm N, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun κ _ => ?_
    have hsN : 0 < s / (m : ℝ) ^ N := by have : (0 : ℝ) < m := by exact_mod_cast hm
                                         positivity
    rw [← psiC_add_sum hD hm (descCorner a s m N κ) hsN ε]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Cube.descCorner_succ a s hm N κ l, Cube.div_pow_succ]

/-- A nonempty core gives `F_ε(C) ≥ 1`. -/
theorem one_le_fcount_of_mem {D : ContMetric d} {a : Fin d → ℝ} {s ε : ℝ} {x : Rd d}
    (hx : x ∈ freeCore D ε (cube a s)) : 1 ≤ fcount D a s ε := by
  unfold fcount freeCoreNum coverNum
  rw [Order.one_le_iff_ne_zero, Ne, Metric.externalCoveringNumber_eq_zero]
  exact Set.Nonempty.ne_empty ⟨D.pt x, x, hx, rfl⟩

end MinkowskiContent.Positivity
