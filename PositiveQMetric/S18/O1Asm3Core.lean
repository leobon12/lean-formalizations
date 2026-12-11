import PositiveQMetric.S18.O1RealParts
import PositiveQMetric.S18.C7ProfBridge
import PositiveQMetric.S18.T18PDbClose

/-!
# O1-Asm3, part 1: piece (iii) of Lemma 13.28's construction in configuration form, and the derivation

Piece (iii) of `S18/O1RealParts.lean` is `O1AssemblyInputAll`: a tolerance `t > 0` such that, almost surely at
every placement, every port menu at tolerance `t·c(r)` has a stub budget `κ > 0` with which every frame bundle
(`O1FrameBundle`) gives O1-Geo's construction data (`o1realDataSet`).

**Configuration form** (QAUDIT-9 §N, N4.2; ruling Q72). The deterministic core `O1Asm3CoreInput` is stated for
**arbitrary** rules `D, E` at an arbitrary field `h` (so for an arbitrary metric pair: take the constant rules
`fun _ => A`, `fun _ => B`, `o1asm3_core_pair`), at an arbitrary placement `(w, r)` with `c r > 0`, under only the
deterministic regularity `O1Asm3Reg` of the recentred pair: two-sided comparability with constants `c*, C`
(Cor. 13.9's form) and continuity of both coordinate maps. The tolerance `t` depends only on `K₀, c₁, c*, C`.
No measure appears. Piece (iii) does not read any success set: Lemma 13.12's charts are supplied by the frame
bundle (piece (i) builds them on the prescribed annuli, `o1cfg_frame`).

**The derivation** `o1asm3_holds_of_core : O1Asm3CoreInput p → O1AssemblyInputAll p` (proved): `c*, C` from
Corollary 13.9 (`S15.t13acm_pairCor139A`), the recentred metrics are positive multiples of the original ones
almost surely (`t18wl_rec_eq_scale_ae`), comparability is scale invariant (`o1asm3_comparable_scale`), and the
coordinate maps of the recentred metrics are continuous almost surely (`t18wl_rule_good` with bounded balls,
`t18pdbc_boundedBalls`).

**Status (ruling Q73, AUD-SPLIT4 §F).** The plain-bundle core `O1Asm3CoreInput` is NOT proved and is not expected to
be provable the paper's way: the plain `O1FrameBundle` does not carry S16's protected star, so the insertion and cut
routes cannot be kept off the stubs, where every admissible profile has weight `≥ 1`. It is kept only as the plain
interface. The proved core is `O1Asm3CoreTInput` (`S18/O1Asm3T.lean`, with `O1FrameBundleT`), giving
`o1asm3T_holds : O1AssemblyInputTAll p`. This file's `o1asm3DataAt`, `O1Asm3Reg`, `o1asm3_comparable_scale` and
`o1asm3_reg_ae` are used there.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. The construction data at a placement -/

/-- **O1-Geo's construction data at the placement `(w, r)`** (the body of `o1realDataSet`, at a general placement):
a `Λ`-bounded K₀-admissible template whose placement carries O1-Geo's construction data for the recentred
metrics, with a strict cutoff reserve and the carrier strictly inside `{q < ρ} ∪ ⋃ holes`. -/
def o1asm3DataAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (w : Space p.d) (r : ℝ) (h : Distribution p.d) : Prop :=
  ∃ (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d))) (Λ : ℝ)
      (Dat : O1GeoData D E r w (o1certPlaceC7S p.ξ.1 c c₁ τ w r) h),
    O1TplBnd K₀ Λ τ ∧
    Dat.C * (o1certPlaceC7S p.ξ.1 c c₁ τ w r).base.A / Dat.lamM < Dat.Tch ∧
    Dat.Z ⊆ {y | Dat.Fr.q y < o1geoρ Dat.Fr} ∪ ⋃ i, Dat.Ch.holeL i

/-- The construction-data set of O1-Real is the placement form at `(z + v (j+σ), 64^{j+σ})`. -/
theorem o1asm3_mem_realDataSet_iff {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ : ℝ}
    {K₀ : T18C7Consts} {v : ℤ → Space p.d} {σ j : ℤ} {z : Space p.d} {h : Distribution p.d} :
    h ∈ o1realDataSet p D E c c₁ K₀ v σ j z ↔
      o1asm3DataAt p D E c c₁ K₀ (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)) h := Iff.rfl

/-! ## §2. Regularity of a configuration and the core -/

/-- **The deterministic regularity of a (recentred) metric pair used by piece (iii)**: two-sided comparability
with constants `c*, C` (Corollary 13.9's form), and continuity of both coordinate maps. -/
structure O1Asm3Reg {d : ℕ} (A B : ExtMetric (Space d)) (cstar C : ℝ) : Prop where
  comp : MetricComparable A B cstar C
  Aval : Continuous A.val
  Bval : Continuous B.val

/-- **Piece (iii)'s deterministic core, configuration form.** For every record `K₀`, ratio `c₁` and comparability
constants `0 < c* ≤ C` there is a tolerance `t > 0` such that, for **arbitrary** rules `D, E`, profile `c`, placement
`(w, r)` with `r > 0`, `c r > 0`, and field `h` whose recentred pair satisfies `O1Asm3Reg … c* C`, every port menu
at tolerance `t·c(r)` covering the canonical eligible contacts has a stub budget `κ > 0` with which every frame
bundle gives the construction data at `(w, r)`. -/
def O1Asm3CoreInput (p : Parameters) : Prop :=
  ∀ (K₀ : T18C7Consts) (c₁ cstar C : ℝ), 0 < cstar → ∃ t : ℝ, 0 < t ∧
    ∀ (D E : Rule p) (c : ℝ → ℝ) (w : Space p.d) (r : ℝ) (h : Distribution p.d), 0 < r → 0 < c r →
      O1Asm3Reg (D (t18wlRec r w h)).toExtMetric (E (t18wlRec r w h)).toExtMetric cstar C →
      ∀ M : O1PortMenu (E (t18wlRec r w h)).toExtMetric w r (t * c r)
          (o1pContacts p D c c₁ K₀ w r h),
        ∃ κ : ℝ, 0 < κ ∧
          ∀ _B : O1FrameBundle (D' := (D (t18wlRec r w h)).toExtMetric) M c₁ κ,
            o1asm3DataAt p D E c c₁ K₀ w r h

/-- **The core for an arbitrary metric pair** `(A, B)` (the constant rules; the field is irrelevant). -/
theorem o1asm3_core_pair {p : Parameters} (H : O1Asm3CoreInput p) (K₀ : T18C7Consts) (c₁ cstar C : ℝ)
    (hcs : 0 < cstar) : ∃ t : ℝ, 0 < t ∧
      ∀ (A B : LSCMetric (Space p.d)) (c : ℝ → ℝ) (w : Space p.d) (r : ℝ), 0 < r → 0 < c r →
        O1Asm3Reg A.toExtMetric B.toExtMetric cstar C →
        ∀ M : O1PortMenu B.toExtMetric w r (t * c r)
            (o1pContacts p (fun _ => A) c c₁ K₀ w r 0),
          ∃ κ : ℝ, 0 < κ ∧
            ∀ _B : O1FrameBundle (D' := A.toExtMetric) M c₁ κ,
              o1asm3DataAt p (fun _ => A) (fun _ => B) c c₁ K₀ w r 0 := by
  obtain ⟨t, ht, Ht⟩ := H K₀ c₁ cstar C hcs
  exact ⟨t, ht, fun A B c w r hr hcr hreg M => Ht (fun _ => A) (fun _ => B) c w r 0 hr hcr hreg M⟩

/-! ## §3. The derivation of piece (iii) -/

/-- Comparability is invariant under a common positive scaling. -/
theorem o1asm3_comparable_scale {X : Type*} {A B : ExtMetric X} {cs C k : ℝ} (hk : 0 < k)
    (h : MetricComparable A B cs C) :
    MetricComparable (A.scale k hk) (B.scale k hk) cs C := by
  refine ⟨h.lower_pos, h.constants_le, fun x y => ?_, fun x y => ?_⟩
  · show ENNReal.ofReal cs * (ENNReal.ofReal k * A (x, y)) ≤ ENNReal.ofReal k * B (x, y)
    rw [mul_left_comm]
    gcongr
    exact h.lower x y
  · show ENNReal.ofReal k * B (x, y) ≤ ENNReal.ofReal C * (ENNReal.ofReal k * A (x, y))
    rw [mul_left_comm]
    gcongr
    exact h.upper x y

/-- **Almost surely, every recentred pair is regular** with Corollary 13.9's constants: `c₀ D ≤ E ≤ C₀ D` for the
original pair transfers to every recentred pair by Weyl scaling, and bounded balls give continuous coordinate maps. -/
theorem o1asm3_reg_ae (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ ∀ᵐ h ∂(i11Law p), ∀ (r : ℝ) (w : Space p.d),
      O1Asm3Reg (D (t18wlRec r w h)).toExtMetric (E (t18wlRec r w h)).toExtMetric c₀ (max C₀ c₀) := by
  obtain ⟨c₀, C₀, hc₀, hlow, hup, -⟩ := S15.t13acm_pairCor139A p (s21sq_xferA_of_pos p hQ)
    (s09_uniformEstimates_holds p hQ) D E hD hDpre hE hEpre
  have hB := t18pdbc_boundedBalls p hQ
  obtain ⟨GD, hGD, hGDc, -⟩ := t18wl_rule_good p D hDpre (hB D hD)
  obtain ⟨GE, hGE, hGEc, -⟩ := t18wl_rule_good p E hEpre (hB E hE)
  refine ⟨c₀, C₀, hc₀, ?_⟩
  filter_upwards [hlow.2, hup.2, t18wl_rec_eq_scale_ae p D hDpre, t18wl_rec_eq_scale_ae p E hEpre,
    hGD, hGE] with h hl hu hsD hsE hgD hgE r w
  have hcomp : MetricComparable (D h).toExtMetric (E h).toExtMetric c₀ (max C₀ c₀) :=
    ⟨hc₀, le_max_right _ _, fun x y => hl x y, fun x y => (hu x y).trans
      (by gcongr; exacts [le_max_left _ _, le_rfl])⟩
  refine ⟨?_, hGDc h hgD r w, hGEc h hgE r w⟩
  rw [hsD r w, hsE r w]
  exact o1asm3_comparable_scale _ hcomp

/-- **Piece (iii) from its configuration-form core** (`O1AssemblyInputAll`). -/
theorem o1asm3_holds_of_core (p : Parameters) (H : O1Asm3CoreInput p) : O1AssemblyInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc _ARev pRev _hp0 _hp1 b₂ _hb₂ c₁ _hc₁ K₀
  obtain ⟨c₀, C₀, hc₀, hreg⟩ := o1asm3_reg_ae p hQ hD hDpre hE hEpre
  obtain ⟨t, ht, Ht⟩ := H K₀ c₁ c₀ (max C₀ c₀) hc₀
  refine ⟨t, ht, fun v σ j z => ?_⟩
  filter_upwards [hreg] with h hh
  intro M
  have hr : (0 : ℝ) < (64 : ℝ) ^ (j + σ) := zpow_pos (by norm_num) _
  exact Ht D E c (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)) h hr (hc _ hr).1
    (hh ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))) M

end PositiveQMetric

#print axioms PositiveQMetric.o1asm3_mem_realDataSet_iff
#print axioms PositiveQMetric.o1asm3_core_pair
#print axioms PositiveQMetric.o1asm3_comparable_scale
#print axioms PositiveQMetric.o1asm3_reg_ae
#print axioms PositiveQMetric.o1asm3_holds_of_core
