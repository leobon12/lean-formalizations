import MinkowskiContent.Coarse.Defs
import HigherDimLQGMetric.Events.Defs

/-!
# Basic facts on internal covering numbers (blueprint B §0, N1–N6; packet MA-2)

Source: [MC] §2, §7; blueprint `blueprint/B.md` §0 ("Covering numbers", N1–N6, owner left open) and `blueprint/A.md` §A13.0
(finiteness of `N_ε(C; D^{3C})`). For `N_ε(C; D^U) = internalCoverNum D U ε C` (centres in `U`):

* N1: `internalCoverNum_mono_set` (monotone in `C`), `internalCoverNum_anti_radius` (antitone in `ε`);
* N2/N6: `internalCoverNum_le_of_internal_le` (if `D₁^U ≤ λ D₂^U` on `U` then `N_ε(C; D₁^U) ≤ N_{ε/λ}(C; D₂^U)`), together
  with `internalCoverNum_smul` (`Coarse/Defs.lean`);
* N3: `internalCoverNum_union` (subadditivity);
* N4: `internalCoverNum_le_one_of_diamIn_le` (`diam(C; D^U) ≤ ε`, `C ⊆ U` ⇒ `N_ε ≤ 1`);
* N5: `diamIn_le_of_internalCoverNum_le_one` (`N_ε ≤ 1` ⇒ `diam(C; D^U) ≤ 2ε`);
* finiteness: `internalCoverNum_lt_top` (`D` length, `U` open, `C ⊆ U` compact, `ε > 0`).

`diamIn` is HigherDimLQGMetric's internal diameter `⨆_{u,v ∈ C} D^U(u, v)`.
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

/-- **N1**: monotone in the covered set. -/
theorem internalCoverNum_mono_set (D : ContMetric d) (U : Set (Rd d)) (ε : ℝ) {C C' : Set (Rd d)}
    (h : C ⊆ C') : internalCoverNum D U ε C ≤ internalCoverNum D U ε C' :=
  le_iInf₂ fun S hSU => le_iInf fun hS => iInf₂_le_of_le S hSU (iInf_le_of_le (fun x hx => hS x (h hx)) le_rfl)

/-- **N1**: antitone in the radius. -/
theorem internalCoverNum_anti_radius (D : ContMetric d) (U C : Set (Rd d)) {ε ε' : ℝ} (h : ε ≤ ε') :
    internalCoverNum D U ε' C ≤ internalCoverNum D U ε C :=
  le_iInf₂ fun S hSU => le_iInf fun hS => iInf₂_le_of_le S hSU (iInf_le_of_le
    (fun x hx => by
      obtain ⟨c, hc, hxc⟩ := hS x hx
      exact ⟨c, hc, hxc.trans (ENNReal.ofReal_le_ofReal h)⟩) le_rfl)

/-- **N2/N6, comparison**: if `D₁^U ≤ λ D₂^U` on `U × U` (`λ > 0`) then `N_ε(C; D₁^U) ≤ N_{ε/λ}(C; D₂^U)` (`C ⊆ U`). -/
theorem internalCoverNum_le_of_internal_le {D₁ D₂ : ContMetric d} {U C : Set (Rd d)} (hCU : C ⊆ U) {c : ℝ}
    (hc : 0 < c) (h : ∀ x ∈ U, ∀ y ∈ U, D₁.internal U x y ≤ ENNReal.ofReal c * D₂.internal U x y) (ε : ℝ) :
    internalCoverNum D₁ U ε C ≤ internalCoverNum D₂ U (ε / c) C := by
  refine le_iInf₂ fun S hSU => le_iInf fun hS => iInf₂_le_of_le S hSU (iInf_le_of_le (fun x hx => ?_) le_rfl)
  obtain ⟨s, hs, hxs⟩ := hS x hx
  refine ⟨s, hs, (h x (hCU hx) s (hSU hs)).trans ?_⟩
  calc ENNReal.ofReal c * D₂.internal U x s ≤ ENNReal.ofReal c * ENNReal.ofReal (ε / c) := by gcongr
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne']

/-- A cover realizing a finite bound. -/
theorem exists_cover_of_coverCount_le {U T : Set (Rd d)} {ρ : Rd d → Rd d → ℝ≥0∞} {ε : ℝ≥0∞} {k : ℕ}
    (h : coverCount U T ρ ε ≤ k) : ∃ S ⊆ U, (∀ x ∈ T, ∃ c ∈ S, ρ x c ≤ ε) ∧ S.encard ≤ k := by
  have hlt : coverCount U T ρ ε < (k : ℕ∞) + 1 :=
    h.trans_lt ((ENat.lt_add_one_iff (ENat.natCast_ne_top k)).2 le_rfl)
  simp only [coverCount, iInf_lt_iff] at hlt
  obtain ⟨S, hSU, hS, hSk⟩ := hlt
  exact ⟨S, hSU, hS, (ENat.lt_add_one_iff (ENat.natCast_ne_top k)).1 hSk⟩

/-- **N3**: subadditivity in the covered set. -/
theorem internalCoverNum_union (D : ContMetric d) (U : Set (Rd d)) (ε : ℝ) (C C' : Set (Rd d)) :
    internalCoverNum D U ε (C ∪ C') ≤ internalCoverNum D U ε C + internalCoverNum D U ε C' := by
  rw [internalCoverNum_eq_coverCount, internalCoverNum_eq_coverCount, internalCoverNum_eq_coverCount]
  induction h₁ : coverCount U C (D.internal U) (ENNReal.ofReal ε) using ENat.recTopCoe with
  | top => simp
  | coe k =>
    induction h₂ : coverCount U C' (D.internal U) (ENNReal.ofReal ε) using ENat.recTopCoe with
    | top => simp
    | coe k' =>
      obtain ⟨S, hSU, hS, hSk⟩ := exists_cover_of_coverCount_le h₁.le
      obtain ⟨S', hSU', hS', hSk'⟩ := exists_cover_of_coverCount_le h₂.le
      refine (coverCount_le_encard (S := S ∪ S') (union_subset hSU hSU') fun x hx => ?_).trans
        ((encard_union_le S S').trans (add_le_add hSk hSk'))
      rcases hx with hx | hx
      · obtain ⟨c, hc, hxc⟩ := hS x hx
        exact ⟨c, Or.inl hc, hxc⟩
      · obtain ⟨c, hc, hxc⟩ := hS' x hx
        exact ⟨c, Or.inr hc, hxc⟩

/-- **N4**: a nonempty set of `D^U`-diameter `≤ ε` inside `U` is covered by one ball (centre in it). -/
theorem internalCoverNum_le_one_of_diamIn_le {D : ContMetric d} {U C : Set (Rd d)} (hCU : C ⊆ U) {ε : ℝ}
    (h : diamIn D U C ≤ ENNReal.ofReal ε) : internalCoverNum D U ε C ≤ 1 := by
  rcases C.eq_empty_or_nonempty with hC | ⟨c, hc⟩
  · rw [hC, internalCoverNum_eq_coverCount, coverCount_empty]; exact zero_le
  rw [internalCoverNum_eq_coverCount]
  refine (coverCount_le_encard (S := {c}) (singleton_subset_iff.2 (hCU hc)) fun x hx => ⟨c, rfl, ?_⟩).trans_eq
    (encard_singleton c)
  exact le_trans (le_iSup₂_of_le (f := fun u (_ : u ∈ C) => ⨆ v ∈ C, D.internal U u v) x hx
    (le_iSup₂_of_le (f := fun v (_ : v ∈ C) => D.internal U x v) c hc le_rfl)) h

/-- **N5**: if one ball (centre in `U`) covers `C`, then `diam(C; D^U) ≤ 2ε`. -/
theorem diamIn_le_of_internalCoverNum_le_one {D : ContMetric d} {U C : Set (Rd d)} {ε : ℝ}
    (h : internalCoverNum D U ε C ≤ 1) : diamIn D U C ≤ 2 * ENNReal.ofReal ε := by
  rw [internalCoverNum_eq_coverCount] at h
  rcases (coverCount_le_iff 1).1 h with hC | ⟨c, -, hc⟩
  · simp [diamIn, hC]
  refine iSup₂_le fun u hu => iSup₂_le fun v hv => ?_
  obtain ⟨i, hi⟩ := hc u hu
  obtain ⟨j, hj⟩ := hc v hv
  have hij : i = j := Subsingleton.elim i j
  subst hij
  calc D.internal U u v ≤ D.internal U u (c i) + D.internal U (c i) v := D.internal_triangle U u (c i) v
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := by
        rw [D.internal_comm U (c i) v]; exact add_le_add hi hj
    _ = 2 * ENNReal.ofReal ε := (two_mul _).symm

/-- **Finiteness** (A13.0): for a length metric, `N_ε(C; D^U) < ∞` (`U` open, `C ⊆ U` compact, `ε > 0`). -/
theorem internalCoverNum_lt_top {D : ContMetric d} (hD : D.IsLength) {U C : Set (Rd d)} (hU : IsOpen U)
    (hC : IsCompact C) (hCU : C ⊆ U) {ε : ℝ} (hε : 0 < ε) : internalCoverNum D U ε C < ⊤ := by
  have hc := D.continuousOn_internal hD hU
  -- around each centre `c ∈ C`, a neighbourhood of points within `ε` of `c` (inside `U`)
  have hN : ∀ c ∈ C, {x | x ∈ U → D.internal U x c < ENNReal.ofReal ε} ∈ 𝓝 c := by
    intro c hcC
    have h1 : ContinuousWithinAt (fun x => D.internal U x c) U c :=
      (hc.comp (continuousOn_id.prodMk continuousOn_const) fun y hy => ⟨hy, hCU hcC⟩) c (hCU hcC)
    have h2 : D.internal U c c < ENNReal.ofReal ε := by
      rw [D.internal_self (hCU hcC)]; exact ENNReal.ofReal_pos.2 hε
    have h3 := h1.eventually (Iio_mem_nhds h2)
    rw [eventually_nhdsWithin_iff] at h3
    exact h3
  obtain ⟨t, htC, hcov⟩ := hC.elim_nhds_subcover _ hN
  refine lt_of_le_of_lt (coverCount_le_encard (S := (t : Set (Rd d))) (fun x hx => hCU (htC x hx))
    fun x hx => ?_) ?_
  · obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨c, hct, (hxc (hCU hx)).le⟩
  · rw [encard_coe_eq_coe_finsetCard]; exact ENat.natCast_lt_top _

end MinkowskiContent.Coarse
