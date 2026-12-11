import PositiveQMetric.S18.PathInsertFieldDC4
import PositiveQMetric.S18.T18WorkR4
import PositiveQMetric.S18.T18PDc3c

/-!
# F4-Link: the repaired record's `hlabCR` from D3c's heavy bin and the core builder

Field 4 (`pairPredecessors`), part (c) of the record `S18PairPredecessorDataRPdC4`
(`S18/PathInsertFieldDC4.lean`, QAUDIT-9 §H2.3, ruling Q44): the clause `hlabCR` with its four
additive conjuncts, in D3c's instantiation (QAUDIT-9 §H4 "D3c"):

* labels `Lab := Space p.d × ℤ × ℕ` (site, level `j` of `Work`, index `k` of the working data),
  `zR := Prod.fst`, `radR (z, j, k) := 64^{j+1}`, the record's `Θ (z, j, k) := Θ z (j+1) k` (R-W:
  `Work`'s level `j` reads R4-a's event at `(z, 64^{j+1})`), `gOf := id` on the sites of `Work`;
* the heavy bin is D3c's `t18pdc3c_separatedHeavyBin_of_d3a` (11134155d) fed by D3a's per-time labels,
  with the lower unit range read off the complement of `t18pdc3cLoEvent` (the third event of R-Ex;
  `t18pdc3c_hlo_of_not_event`, unconditional since c4505ed18);
* the certificate conjunct is `Work`'s clause (a) at each label (`t18c4_cert_of_work`): the label's
  index `k` is the one `Work` exhibits (`t18c4lab`);
* the core's other fields come from ONE named hypothesis, the core builder
  `T18PDc3cCoreBuilderC4` (Prop. 13.19(1) via `harms`, the S17 obligations, the discounted span,
  …), stated at one realization with every fact the heavy bin and D3a provide as input.

The record's outputs then lie in `i11FullOutputEvent3` by R6-F4Record's survivor clause
(`s18_hsurvL_of_coreRWSPdC4`: the crossing clause by lemma L1, the cap passed through, the
certificate from the second conjunct); `t18pdc3c_survivorEvent3_of_buildC4` composes the two.

Main results:
* `t18pdc3c_hlabCR_atC4` — `hlabCR`'s conclusion at one realization;
* **`t18pdc3c_hlabCR_of_buildC4`** — the clause `hlabCR` of `S18PairPredecessorDataRPdC4` in D3c's
  instantiation;
* `t18pdc3c_survivorEvent3_of_buildC4` — the survivor scenes with outputs in event 3.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## D3c's label instantiation -/

/-- D3c's labels: site, level `j` of the working predicate, index `k` of the working data. -/
abbrev T18C4Lab (d : ℕ) : Type := Space d × ℤ × ℕ

/-- The record's `zR` in D3c's instantiation: the site. -/
def t18c4zR {d : ℕ} : T18C4Lab d → Space d := Prod.fst

/-- The record's `radR` in D3c's instantiation: `64^{j+1}` for the level `j` of `Work`. -/
def t18c4radR {d : ℕ} : T18C4Lab d → ℝ := fun i => (64 : ℝ) ^ (i.2.1 + 1)

/-- The record's `Θ` in D3c's instantiation: `Work`'s level `j` reads R4-a's data one level up. -/
def t18c4Θ {d : ℕ} (Θ : Space d → ℤ → ℕ → T18PDc3bArmData d) : T18C4Lab d → T18PDc3bArmData d :=
  fun i => Θ i.1 (i.2.1 + 1) i.2.2

theorem t18c4radR_pos {d : ℕ} (i : T18C4Lab d) : 0 < t18c4radR i :=
  zpow_pos (by norm_num) _

/-- **The certificate from `Work`'s clause (a).** R-W's working predicate at `(z, j)` gives an index
`k` with the label `(z, j, k)`'s certificate (R4-a's event at `(z, 64^{j+1})` for `Θ z (j+1) k`). -/
theorem t18c4_cert_of_work (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH Ha αa βa : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) {ω : Distribution p.d} {z : Space p.d} {j : ℤ}
    (hW : t18WorkR4 p D E c aH Ha αa βa Θ ω z j) :
    ∃ k : ℕ, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (z, j, k) :=
  ((t18WorkR4_iff p D E c aH Ha αa βa Θ ω z j).1 hW).1

open Classical in
/-- The index `k` of a label `(j, g)`: the least index whose certificate holds (`0` if none) — so
that a finite grid (indices `< K₀` of a finite working family) contains every label used. -/
def t18c4K {p : Parameters} (D E : Rule p) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (ω : Distribution p.d) (j : ℤ) (g : Space p.d) : ℕ :=
  if h : ∃ k : ℕ, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k) then Nat.find h else 0

/-- The chosen index carries its certificate, and no smaller index does. -/
theorem t18c4K_spec {p : Parameters} (D E : Rule p) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (ω : Distribution p.d) {j : ℤ} {g : Space p.d}
    (h : ∃ k : ℕ, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k)) :
    ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, t18c4K D E Θ ω j g) ∧
      ∀ k' < t18c4K D E Θ ω j g, ω ∉ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k') := by
  classical
  unfold t18c4K
  split_ifs
  exact ⟨Nat.find_spec h, fun k' hk' => Nat.find_min h hk'⟩

/-- **Finite grids suffice**: if some index `< K₀` certifies the label, the chosen (least) index is
`< K₀` (so a grid with indices `< K₀` of a finite working family contains every label used). -/
theorem t18c4K_lt {p : Parameters} (D E : Rule p) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (ω : Distribution p.d) {j : ℤ} {g : Space p.d} {K₀ : ℕ}
    (hK : ∃ k < K₀, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k)) :
    t18c4K D E Θ ω j g < K₀ := by
  classical
  obtain ⟨k, hk, hc⟩ := hK
  have h : ∃ k : ℕ, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k) := ⟨k, hc⟩
  unfold t18c4K
  split_ifs
  exact lt_of_le_of_lt (Nat.find_min' h hc) hk

/-- The label of a D3a label `(j, g)`: `(g, j, k)` with `Work`'s index `k`. -/
def t18c4lab {p : Parameters} (D E : Rule p) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (ω : Distribution p.d) : ℤ × Space p.d → T18C4Lab p.d :=
  fun jg => (jg.2, jg.1, t18c4K D E Θ ω jg.1 jg.2)

theorem t18c4lab_injective {p : Parameters} (D E : Rule p)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (ω : Distribution p.d) :
    Function.Injective (t18c4lab D E Θ ω) := by
  rintro ⟨j, g⟩ ⟨j', g'⟩ h
  simp only [t18c4lab, Prod.mk.injEq] at h
  obtain ⟨hg, hj, -⟩ := h
  rw [hg, hj]

/-! ## The core builder (the one named hypothesis) -/

/-- **The core builder** (the one named hypothesis of this file; QAUDIT-9 §H4 "D3c": "a heavy bin
and a core builder"). At one realization `ω`, for the heavy bin's output — a bin `b ∈ Bins` and labels
`S0 ⊆ grid b` with the count (13.26) and the core's counting fields `hNk`, `hN`, `herror`, `hθL` in
the forms `t18pdc3c_separatedHeavyBin_of_d3a` proves them — where every label `i = (g, j, k)` of `S0`
is a D3a label at a central time of D3a's crossing portion `[u, v]` (`0 ≤ u < v ≤ L`, inside the
band `11R/8 ≤ ρ ≤ 13R/8`; `T18PDc3aLabelAt` with `gOf := id`), carries R-W's working
predicate at `(g, j)` (hence the arm environment `T18ArmEnv` at `(g, 64^{j+1})`, from which
Prop. 13.19(1)'s `harms` comes by L4) and its certificate, the labels share one level and one
profile, are colour-separated and have units in `[q_b S, 2 q_b S]`: there is a survivor core with
exactly these labels, sites `g`, radii `64^{j+1}`, crossing coefficient `a ≥ aD` and separation
`(2 + gm)·radM ≤ Hsep`.

What the builder must still supply is everything in `S18SurvivorLabelCoreRWSPd` the heavy bin does
not: Prop. 13.19(1) (`elig`, `hinsE`, `heligD`, through `harms`), the insertion charge
(`aI`, `hmcharge`), the S17 obligations `hpath` with `W`, `B`, `A`, the discounted span `hspanS`/
`hinter` (lemma L3), the restoration constants, and the geometric fields read off D3a's labels
(`hvisit`, `hlow`, `hxfar`, `hyfar`, `hlo`, `hhi`, `hspanF`). -/
def T18PDc3cCoreBuilderC4 (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (ω : Distribution p.d) (R : ℝ) (k r : ℕ) (f : T18C4Lab p.d → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) {nc J : ℕ}
    (Fb : ℕ × Fin nc × Fin J × ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (c : ℝ → ℝ)
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (U : T18C4Lab p.d → Set (Space p.d)) (c₁ κ C δ : ℝ)
    (aD : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH Ha αa βa : ℝ)
    (Work : Space p.d → ℤ → Prop) (G : Set ℤ) (AH ε Cw bw r₀ : ℝ) (N n : ℕ)
    (P : ℝ → Space p.d) (L u v : ℝ)
    (Bins : Finset (ℕ × Fin nc × Fin J × ℕ))
    (grid : ℕ × Fin nc × Fin J × ℕ → Finset (T18C4Lab p.d)) (profL : T18C4Lab p.d → Fin J)
    (B₀ v₀ wm a Ccmp Lc : ℝ) : Prop :=
  0 ≤ u → u < v → v ≤ L →
  (∀ τ ∈ Icc u v, 11 * R / 8 ≤ cubicalRadius (P τ) ∧ cubicalRadius (P τ) ≤ 13 * R / 8) →
  ∀ b ∈ Bins, ∀ S0 : Finset (T18C4Lab p.d), S0 ⊆ grid b →
    v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b →
    2 * k ≤ S0.card →
    2 * ⌊(Cw / (1 + Cw)) ^ n * L / (a * assemblyQ b * i11RawUnit p c R 0 ω)⌋₊ * (k * (k - 1)) + 1 ≤
      S0.card →
    ε ^ (B₀ + 1) / assemblyQ b ≤ Ccmp * (a / 2) / 4 →
    a / 2 * k * assemblyQ b * i11RawUnit p c R 0 ω ≤ Lc →
    (∀ i ∈ S0, ∃ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
      T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
        aH AH ε R Cw bw r₀ N n P L u v t i.2.1 i.1) →
    (∀ i ∈ S0, t18WorkR4 p D E c aH Ha αa βa Θ ω i.1 i.2.1) →
    (∀ i ∈ S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i) →
    (∀ i ∈ S0, ∀ i' ∈ S0, i.2.1 = i'.2.1 ∧ profL i = profL i') →
    (∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
      wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (i'.2.1 + 1)) < cubicalRadius (i.1 - i'.1)) →
    (∀ i ∈ S0, assemblyQ b * i11RawUnit p c R 0 ω ≤ i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ∧
      i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ≤ 2 * assemblyQ b * i11RawUnit p c R 0 ω) →
    ∃ Lc' : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f Sel x y (Fb b) c (θb b) U
        (bA b) c₁ κ C δ,
      Lc'.S0 = S0 ∧ (∀ i ∈ S0, Lc'.z i = t18c4zR i ∧ Lc'.rad i = t18c4radR i) ∧ aD ≤ Lc'.a ∧
        (2 + Lc'.gm) * Lc'.radM ≤ Lc'.Hsep

/-! ## `hlabCR`'s conclusion at one realization -/

/-- **`hlabCR`'s conclusion at one realization** (D3c's instantiation). Along a path `P` on
`[0, L]` with D3a's per-time labels at every central time of `[u, v]` (for the record's `Work`, which
implies R-W's predicate `t18WorkR4` and holds only at lattice sites, `gOf := id`), outside D3c-hlo's
event `t18pdc3cLoEvent` and under the constants of `t18pdc3c_separatedHeavyBin_of_d3a`, the core
builder gives a bin `b`, a survivor core `L` with labels in `grid b` and the count (13.26), and the
four additive conjuncts of `S18PairPredecessorDataRPdC4.hlabCR`: sites `zR` and radii `radR`,
the certificate (from `Work`'s clause (a), `t18c4_cert_of_work`), `aD ≤ a`, `(2 + gm)·radM ≤ Hsep`. -/
theorem t18pdc3c_hlabCR_atC4 (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (ω : Distribution p.d) (R : ℝ) (k r : ℕ) (f : T18C4Lab p.d → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) (M : ℕ) [NeZero M] (J : ℕ)
    (Fb : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d) →
      C(Space p.d, ℝ)) (c : ℝ → ℝ)
    (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ)
    (U : T18C4Lab p.d → Set (Space p.d)) (c₁ κ C δ : ℝ)
    (aD : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH Ha αa βa : ℝ)
    (Work : Space p.d → ℤ → Prop) (G : Set ℤ) {AH ε Cw bw r₀ : ℝ} {N n : ℕ}
    (P : ℝ → Space p.d) {L u v : ℝ}
    (grid : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (profL : T18C4Lab p.d → Fin J) (idx : ℤ × Space p.d → Fin p.d → ℤ) (mesh : ℤ → ℝ)
    {B₀ θ₀ ℓ₀ v₀ Lcap wm a Ccmp Lc : ℝ}
    -- `Work` is R-W's predicate, at lattice sites
    (hWorkR4 : ∀ z j, Work z j → t18WorkR4 p D E c aH Ha αa βa Θ ω z j)
    (hWorkSite : ∀ z j, Work z j → z = gridPoint (mesh (j + 1)) (idx (j, z)))
    -- D3a's per-time labels along `P`
    (hu0 : 0 ≤ u) (huv' : u < v) (hvL : v ≤ L) (hP : ContinuousOn P (Icc 0 L))
    (hbandUV : ∀ τ ∈ Icc u v, 11 * R / 8 ≤ cubicalRadius (P τ) ∧ cubicalRadius (P τ) ≤ 13 * R / 8)
    (hlabels : ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4), ∃ j : ℤ, ∃ g : Space p.d,
      T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
        aH AH ε R Cw bw r₀ N n P L u v t j g)
    (hlen : ∀ a ∈ Icc 0 L, ∀ c ∈ Icc 0 L, a ≤ c →
      (D ω).toExtMetric (P a, P c) ≤ ENNReal.ofReal (c - a))
    -- the lower unit range (R-Ex's third event)
    (hLo : ω ∉ t18pdc3cLoEvent p c B₀ ε R)
    -- grid membership by site, level, colour, profile (design of the record's `grid`)
    (hgrid : ∀ t j g kk, T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work
        (fun _ z => z) G aH AH ε R Cw bw r₀ N n P L u v t j g →
      ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, kk) →
      (∀ k' < kk, ω ∉ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k')) →
      ((g, j, kk) : T18C4Lab p.d) ∈ grid (t18pdc3cKey ε R (i11RawUnit p c R 0 ω) (j + 1)
        (t18pdc3cColor M (idx (j, g))) (profL (g, j, kk))
        (i11RawUnit p c ((64 : ℝ) ^ (j + 1)) g ω)))
    -- D3c's constants
    (hB₀ : 0 ≤ B₀) (hθ₀ : 0 ≤ θ₀) (hε : 0 < ε) (hεe : ε < Real.exp (-1)) (hε32 : 32 * ε ≤ 1)
    (hR : 0 < R) (haH : 0 < aH) (hCw : 0 ≤ Cw) (hLcap : L ≤ Lcap * i11RawUnit p c R 0 ω)
    (hwinr : 2 * (ε * R) ≤ r₀ / bw ^ N) (hwin : (Cw / (1 + Cw)) ^ n * Lcap ≤ aH * ε ^ θ₀)
    (hAH : 0 < AH) (hS : 0 < i11RawUnit p c R 0 ω) (hℓ₀ : 0 < ℓ₀)
    (huv : ℓ₀ * i11RawUnit p c R 0 ω ≤ v - u)
    (hv₀ : v₀ ≤ ℓ₀ / (12 * AH * t18pdc3cCB (Fintype.card (Fin p.d → ZMod M)) J B₀))
    (hmesh : ∀ j, 0 < mesh j) (hsep : ∀ j, 2 * wm * (64 : ℝ) ^ j < M * mesh j)
    (ha : 0 < a) (hLc : ℓ₀ * i11RawUnit p c R 0 ω ≤ Lc)
    (hsmallk : 2 * k * ε ^ θ₀ * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallN : (2 * ((Cw / (1 + Cw)) ^ n * Lcap) / a * ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) *
      (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallE : 2 * ε ≤ Ccmp * (a / 2) / 4) (hsmallθ : a / 2 * k * ε ^ θ₀ ≤ ℓ₀)
    -- the core builder
    (hbuild : T18PDc3cCoreBuilderC4 p D E ω R k r f Sel x y Fb c θb bA U c₁ κ C δ aD Θ aH Ha αa βa
      Work G AH ε Cw bw r₀ N n P L u v
      (assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε) grid profL B₀ v₀ wm a Ccmp Lc) :
    ∃ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε,
      ∃ Lc' : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f Sel x y (Fb b) c (θb b) U
        (bA b) c₁ κ C δ,
        Lc'.S0 ⊆ grid b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (Lc'.S0.card : ℝ) * assemblyQ b
        ∧ (∀ i ∈ Lc'.S0, Lc'.z i = t18c4zR i ∧ Lc'.rad i = t18c4radR i)
        ∧ (∀ i ∈ Lc'.S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i)
        ∧ aD ≤ Lc'.a
        ∧ (2 + Lc'.gm) * Lc'.radM ≤ Lc'.Hsep := by
  set lab := t18c4lab D E Θ ω with hlabdef
  have hlab : Function.Injective lab := t18c4lab_injective D E Θ ω
  set A := (D ω).toExtMetric with hA
  set s : ℝ → Space p.d → ℝ := fun r z => i11RawUnit p c r z ω with hs
  -- a D3a label `(j, g)` carries `Work g j`, hence R-W's predicate and its certificate
  have hWorkOf : ∀ t j g, T18PDc3aLabelAt A s Work (fun _ z => z) G aH AH ε R Cw bw r₀ N n P L u v
      t j g → Work g j := by
    intro t j g hG
    obtain ⟨z, hz, hzg⟩ := hG.1.2.2
    exact hzg ▸ hz
  have hspecOf : ∀ t j g, T18PDc3aLabelAt A s Work (fun _ z => z) G aH AH ε R Cw bw r₀ N n P L u v
      t j g → ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (lab (j, g)) ∧
        ∀ k' < t18c4K D E Θ ω j g, ω ∉ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k') :=
    fun t j g hG =>
      t18c4K_spec D E Θ ω (t18c4_cert_of_work p D E c aH Ha αa βa Θ (hWorkR4 g j (hWorkOf t j g hG)))
  have hcertOf : ∀ t j g, T18PDc3aLabelAt A s Work (fun _ z => z) G aH AH ε R Cw bw r₀ N n P L u v
      t j g → ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (lab (j, g)) := fun t j g hG =>
    (hspecOf t j g hG).1
  have hε1 : ε ≤ 1 := by linarith
  have hlo := t18pdc3c_hlo_of_not_event p c hε1 hR hLo A Work (fun _ z => z) G aH AH Cw bw r₀ L u v
    N n P
  obtain ⟨b, hb, S0, hS0, hcount, hNk, hN, herr, hθL, Λ, hΛS, hsame, hsepΛ, hunit, -⟩ :=
    t18pdc3c_separatedHeavyBin_of_d3a (Lab := T18C4Lab p.d) A s Work (fun _ z => z) G P lab hlab M
      J hB₀ hθ₀ hε hεe hε32 hR hu0 huv' hvL hP hlabels idx mesh (fun jg => profL (lab jg)) grid
      (fun t j g hG => hWorkSite g j (hWorkOf t j g hG))
      (fun t j g hG => hgrid t j g _ hG (hcertOf t j g hG) (hspecOf t j g hG).2)
      hlo hlen haH hCw hLcap hwinr hwin hAH hS hℓ₀ huv hv₀ hmesh hsep (k := k) (Ccmp := Ccmp) ha hLc
      hsmallk hsmallN hsmallE hsmallθ
  -- the labels of `S0` are the images of `Λ`
  have hmem : ∀ i ∈ S0, ∃ jg ∈ Λ, lab jg.1 = i := by
    intro i hi
    rw [hΛS] at hi
    obtain ⟨jg, hjg, he⟩ := Finset.mem_map.mp hi
    exact ⟨jg, hjg, he⟩
  have hfst : ∀ jg : ℤ × Space p.d, (lab jg).1 = jg.2 := fun _ => rfl
  have hsnd : ∀ jg : ℤ × Space p.d, (lab jg).2.1 = jg.1 := fun _ => rfl
  have hlabS : ∀ i ∈ S0, ∃ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
      T18PDc3aLabelAt A s Work (fun _ z => z) G aH AH ε R Cw bw r₀ N n P L u v t i.2.1 i.1 := by
    intro i hi
    obtain ⟨jg, -, rfl⟩ := hmem i hi
    obtain ⟨t, ht, hG⟩ := jg.2
    exact ⟨t, ht, hG⟩
  have hWS : ∀ i ∈ S0, t18WorkR4 p D E c aH Ha αa βa Θ ω i.1 i.2.1 := by
    intro i hi
    obtain ⟨t, -, hG⟩ := hlabS i hi
    exact hWorkR4 _ _ (hWorkOf t _ _ hG)
  have hcertS : ∀ i ∈ S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i := by
    intro i hi
    obtain ⟨jg, -, rfl⟩ := hmem i hi
    obtain ⟨t, -, hG⟩ := jg.2
    exact hcertOf t _ _ hG
  have hsameS : ∀ i ∈ S0, ∀ i' ∈ S0, i.2.1 = i'.2.1 ∧ profL i = profL i' := by
    intro i hi i' hi'
    obtain ⟨jg, hjg, rfl⟩ := hmem i hi
    obtain ⟨jg', hjg', rfl⟩ := hmem i' hi'
    exact hsame jg hjg jg' hjg'
  have hsepS : ∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
      wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (i'.2.1 + 1)) < cubicalRadius (i.1 - i'.1) := by
    intro i hi i' hi' hne
    obtain ⟨jg, hjg, rfl⟩ := hmem i hi
    obtain ⟨jg', hjg', rfl⟩ := hmem i' hi'
    exact hsepΛ jg hjg jg' hjg' (fun h => hne (h ▸ rfl))
  have hunitS : ∀ i ∈ S0, assemblyQ b * i11RawUnit p c R 0 ω ≤
      i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ∧
      i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ≤ 2 * assemblyQ b * i11RawUnit p c R 0 ω := by
    intro i hi
    obtain ⟨jg, hjg, rfl⟩ := hmem i hi
    exact hunit jg hjg
  obtain ⟨Lc', hS0eq, hzr, haD, hHsep⟩ := hbuild hu0 huv' hvL hbandUV b hb S0 hS0 hcount hNk hN herr hθL hlabS hWS
    hcertS hsameS hsepS hunitS
  refine ⟨b, hb, Lc', hS0eq ▸ hS0, hS0eq ▸ hcount, fun i hi => hzr i (hS0eq ▸ hi),
    fun i hi => hcertS i (hS0eq ▸ hi), haD, hHsep⟩

/-! ## The common path as D3a's geodesic -/

/-- **The record's common path is a unit-speed constrained geodesic.** At a good field, for a
selector of constrained constant-speed geodesics and distinct endpoints at finite constrained
distance, the common unit path `s18CommonUnitPath` (lifted to `K`) is a `K`-geodesic on
`[0, D_ω[K](x, y)]` with unit speed, continuous, from `x` to `y`, of positive length. -/
theorem t18c4_commonPath_geodesic (p : Parameters) (D : Rule p) {R : ℝ}
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    {ω : Distribution p.d} (hg : ω ∈ s18GoodField p D)
    (hfin : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤) :
    ∃ Q : ℝ → cappedConstraint (0 : Space p.d) R,
      (∀ τ, (Q τ : Space p.d) =
        s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ) ∧
      ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0
        (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω) ∧
      HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d))
        (Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω)) ∧
      ContinuousOn (fun τ => (Q τ : Space p.d))
        (Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω)) ∧
      (Q 0 : Space p.d) = x ∧
      (Q (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω) : Space p.d) = y ∧
      0 < s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω := by
  have hKc : IsCompact (cappedConstraint (0 : Space p.d) R) := isCompact_cappedConstraint _ _
  obtain ⟨L', hL'pos, hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    i11_commonPath_speed p D Sel hKc x y hxy hSelRel ω (Real.exp_pos _) (s18_pin_eq p D hg) hfin
  have hLL' : (L' : ℝ) = s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω := by
    rw [s18CommonLength, hIL, ENNReal.coe_toReal]
  have hL : 0 < s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω := hLL' ▸ hL'pos
  obtain ⟨hPc, -, hPu, hP0, hPL⟩ :=
    s18_unitPath_of_geodesic (D ω).toExtMetric x y _ hγc hγK hγ0 hγ1 hLL' hL hspeed hIL
      (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω) (fun _ => rfl)
  have hPK : ∀ τ, s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ ∈
      cappedConstraint (0 : Space p.d) R := by
    intro τ
    have he : s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ =
        Set.IccExtend zero_le_one (Sel (s18Pin ω))
          ((Set.projIcc (0 : ℝ) 1 zero_le_one
            (τ / s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω) : unitInterval) : ℝ) := by
      rw [Set.IccExtend_val]
      rfl
    rw [he]
    exact hγK (Set.projIcc (0 : ℝ) 1 zero_le_one _).2
  have hPcont : Continuous (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω) :=
    ((ContinuousMap.IccExtendCM (Sel (s18Pin ω))).continuous).comp (continuous_id.div_const _)
  refine ⟨fun τ => ⟨_, hPK τ⟩, fun τ => rfl, ⟨hPc, ?_⟩, hPu, hPcont.continuousOn, hP0, hPL, hL⟩
  have hx' : (⟨_, hPK 0⟩ : cappedConstraint (0 : Space p.d) R) = x := Subtype.ext hP0
  have hy' : (⟨_, hPK (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω)⟩ :
      cappedConstraint (0 : Space p.d) R) = y := Subtype.ext hPL
  change (D ω).toExtMetric.len (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω)
      0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω) =
    (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (⟨_, hPK 0⟩,
      ⟨_, hPK (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω)⟩)
  rw [hx', hy', hIL, S15.len_eq_of_hasUnitSpeedOn hPu le_rfl hL.le le_rfl, sub_zero, ← hLL',
    ENNReal.ofReal_coe_nnreal]

/-! ## The clause `hlabCR` -/

/-- **The core builder at every realization of `hlabCR`** (the named hypothesis
`T18PDc3cCoreBuilderC4`, quantified as the record's clause is): for every selector, `ε`, `R`, field
`ω` and menu pair satisfying `hlabCR`'s antecedents, and every window `[u, v]`, the core builder
holds along the record's common path `s18CommonUnitPath` on `[0, D_ω[K](x, y)]`, for D3a's labels
(level span constant `AUp`, depth-two shells `(n ε, N ε)` at `r₀ = r₁ R`) and the heavy bin's bins. -/
def T18PDc3cCoreBuilderFieldC4 (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (r k : ℕ) (θ v₀ κ : ℝ)
    (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ) (c₁ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aD : ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH Ha αa βa Cw bw r₁ : ℝ) (n N : ℝ → ℕ)
    (profL : T18C4Lab p.d → Fin J) (wm a : ℝ) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
    ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
      (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
      (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
    ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R →
    ω ∈ s18GoodSet p D E C →
    ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
    (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
    ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
        ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
    ∀ u v : ℝ,
    T18PDc3cCoreBuilderC4 p D E ω R k r f (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
      ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun b Z => F ε R e b Z.card Z) c θb bA U c₁ κ C
      (ε ^ (B₀ + 1)) aD Θ aH Ha αa βa (Work ω) G AUp ε Cw bw (r₁ * R) (N ε) (n ε)
      (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) u v
      (assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε) (grid ε R e) profL B₀ v₀ wm a C
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)

/-- `ε < 1/64` gives `ε < e^{-1}`. -/
theorem t18c4_lt_exp_neg_one {ε : ℝ} (hε : ε < 1 / 64) : ε < Real.exp (-1) := by
  refine hε.trans_le ?_
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
  have := Real.exp_one_lt_d9
  norm_num at this ⊢
  linarith

/-- **F4-Link: the clause `hlabCR` of `S18PairPredecessorDataRPdC4` in D3c's instantiation**
(QAUDIT-9 §H4 "D3c"; ruling Q44). Labels `Space p.d × ℤ × ℕ`, `zR = Prod.fst`,
`radR (z, j, k) = 64^{j+1}`, the record's `Θ (z, j, k) = Θ z (j+1) k`, nc `= M^d` lattice colours,
good levels `G := t18pdbGoodLevels p q₀ Work`, and R-Ex's common event
`Ex ε R := t18ExR4 p D c ℓ Cw bw (r₁ R) n₁ (n₂ ε) N₁ (N₂ ε) B₀ ε R`. At every antecedent of
`hlabCR`: the common path is a unit-speed `K`-geodesic from the inner to the outer menu band
(`t18c4_commonPath_geodesic`); D3a's label geometry (`t18pdc3a_labelGeometry`) runs on it with the
marginal density from Lemma 13.28's marginal (`T18PDbMarginalBound`, a named input), the working
half-density and Lemma 13.14's span event from `ω ∉ badL`, the working crossing from R-W's
predicate, and the macro crossing and shell counts from `ω ∉ Ex`; then `t18pdc3c_hlabCR_atC4` (the
heavy bin with `hlo` from `ω ∉ t18pdc3cLoEvent`, the certificates from `Work`'s clause (a)) and the
core builder `T18PDc3cCoreBuilderFieldC4` give the conclusion with its four conjuncts.

Inputs: `hmarg` (Lemma 13.28's marginal at the profile levels) and `hbuild` (the core builder);
everything else is design (`Work`, `grid`, the menu bands, the constants of D3a and D3c). -/
theorem t18pdc3c_hlabCR_of_buildC4 (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (hcpos : ∀ R, 0 < R → 0 < c R) (AUp ARev pRev : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    -- T08-GA's menu bands
    (hband₁ : ∀ R, 0 < R → ∀ q, cubicalRadius (pt₁ R q) ≤ 5 * R / 4)
    (hband₂ : ∀ R, 0 < R → ∀ q, 7 * R / 4 ≤ cubicalRadius (pt₂ R q))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (r k : ℕ) (θ v₀ κ : ℝ)
    (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ) (c₁ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aD : ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (q₀ Lcap ρ : ℝ)
    -- R-Ex's constants (`r₀ = r₁ R`; depth two grows with `ε`)
    (ℓ Cw bw r₁ : ℝ) (n₁ N₁ : ℕ) (n₂ N₂ : ℝ → ℕ)
    -- R-W: `Work` is R-W's predicate, at lattice sites; grid design
    (aH Ha αa βa : ℝ)
    (hWorkR4 : ∀ ω z j, Work ω z j → t18WorkR4 p D E c aH Ha αa βa Θ ω z j)
    (idx : ℤ × Space p.d → Fin p.d → ℤ) (mesh : ℤ → ℝ)
    (hWorkSite : ∀ ω z j, Work ω z j → z = gridPoint (mesh (j + 1)) (idx (j, z)))
    (profL : T18C4Lab p.d → Fin J)
    (hgridD : ∀ ε R e ω (z : Space p.d) (j : ℤ) (kk : ℕ),
      j ∈ scaleWin ε R ∩ t18pdbGoodLevels p q₀ Work → j + 1 ∈ scaleWin ε R →
      R ≤ cubicalRadius z → cubicalRadius z ≤ 2 * R → Work ω z j →
      ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (z, j, kk) →
      (∀ k' < kk, ω ∉ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (z, j, k')) →
      ((z, j, kk) : T18C4Lab p.d) ∈ grid ε R e (t18pdc3cKey ε R (i11RawUnit p c R 0 ω) (j + 1)
        (t18pdc3cColor M (idx (j, z))) (profL (z, j, kk))
        (i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω)))
    -- constants of D3a
    (hθ14 : 1 / 4 < θ) (hεMax : εMax₀ ≤ 1 / 64) (hεMax16 : εMax₀ ≤ (64 : ℝ) ^ (-(16 : ℝ)))
    (hCw : 0 ≤ Cw) (hbw : 1 < bw) (hr₁ : 0 < r₁) (hbr₁ : bw * r₁ ≤ 1 / 16) (hρ98 : ρ ≤ 9 / 8)
    (hρr : ρ ≤ r₁ / bw ^ N₁) (hocc : (Cw / (1 + Cw)) ^ n₁ * Lcap < ℓ / 4)
    (hLcapη : ∀ ε ∈ Ioo 0 εMax₀, AUp + 2 * s18RecEta B₀ C ε ≤ Lcap)
    -- constants of D3c
    (hB₀ : 0 ≤ B₀) (hθ₀ : 0 ≤ θ₀) (haH : 0 < aH) (hAUp : 0 < AUp) (hℓ : 0 < ℓ)
    (hv₀ : v₀ ≤ ℓ / (12 * AUp * t18pdc3cCB (Fintype.card (Fin p.d → ZMod M)) J B₀))
    {wm a : ℝ} (hmesh : ∀ j, 0 < mesh j) (hsep : ∀ j, 2 * wm * (64 : ℝ) ^ j < M * mesh j)
    (ha : 0 < a)
    (Kw : ℝ) (hKw : 2 ≤ Kw) (hwinr : ∀ ε ∈ Ioo 0 εMax₀, Kw * ε ≤ r₁ / bw ^ N₂ ε)
    (hwin : ∀ ε ∈ Ioo 0 εMax₀, (Cw / (1 + Cw)) ^ n₂ ε * Lcap ≤ aH * ε ^ θ₀)
    (hsmallk : ∀ ε ∈ Ioo 0 εMax₀, 2 * k * ε ^ θ₀ * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallN : ∀ ε ∈ Ioo 0 εMax₀, (2 * ((Cw / (1 + Cw)) ^ n₂ ε * Lcap) / a *
      ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallE : ∀ ε ∈ Ioo 0 εMax₀, 2 * ε ≤ C * (a / 2) / 4)
    (hsmallθ : ∀ ε ∈ Ioo 0 εMax₀, a / 2 * k * ε ^ θ₀ ≤ ℓ)
    -- the named inputs: Lemma 13.28's marginal and the core builder
    (hmarg : T18PDbMarginalBound p q₀ Work (t18pdaProfLevels p D E c ARev pRev σ))
    (hbuild : T18PDc3cCoreBuilderFieldC4 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J
      θ₀ grid f U F σ r k θ v₀ κ θb bA c₁ εMax₀ Θ aD Work (t18pdbGoodLevels p q₀ Work) Lcap ρ
      (fun ε R => t18ExR4 p D c ℓ Cw bw (r₁ * R) n₁ (n₂ ε) N₁ (N₂ ε) B₀ ε R)
      aH Ha αa βa Cw bw r₁ n₂ N₂ profL wm a) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
      S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
        (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
        (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
      ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work (t18pdbGoodLevels p q₀ Work) AUp Lcap ρ
        ε R ∪ t18ExR4 p D c ℓ Cw bw (r₁ * R) n₁ (n₂ ε) N₁ (N₂ ε) B₀ ε R →
      ω ∈ s18GoodSet p D E C →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
          (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
        ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
      ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
          (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
        (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
          (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
          ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
      ∃ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε,
      ∃ L : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f (Sel R e)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
          (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
        L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
        ∧ (∀ i ∈ L.S0, L.z i = t18c4zR i ∧ L.rad i = t18c4radR i)
        ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i)
        ∧ aD ≤ L.a
        ∧ (2 + L.gm) * L.radM ≤ L.Hsep := by
  intro Sel hSel ε hε R hR hdens ω hω hbadEx hgood e he hcap hnm
  set K := cappedConstraint (0 : Space p.d) R with hKdef
  set x : K := ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ with hxdef
  set y : K := ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ with hydef
  set G := t18pdbGoodLevels p q₀ Work with hGdef
  have hε0 : 0 < ε := hε.1
  have hε64 : ε < 1 / 64 := hε.2.trans_le hεMax
  have hε8 : ε ≤ 1 / 8 := by linarith
  have hε32 : 32 * ε ≤ 1 := by linarith
  have hεe : ε < Real.exp (-1) := t18c4_lt_exp_neg_one hε64
  -- the pieces of `badL ∪ Ex`
  have hbad : ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R :=
    fun h => hbadEx (Or.inl h)
  have hEx : ω ∉ t18ExR4 p D c ℓ Cw bw (r₁ * R) n₁ (n₂ ε) N₁ (N₂ ε) B₀ ε R :=
    fun h => hbadEx (Or.inr h)
  have hMac : ω ∉ t18ExMac p D c ℓ R := fun h => hEx (Or.inl (Or.inl h))
  have hShell : ω ∉ t18ExShell p D Cw bw (r₁ * R) n₁ (n₂ ε) N₁ (N₂ ε) R :=
    fun h => hEx (Or.inl (Or.inr h))
  have hLo : ω ∉ t18pdc3cLoEvent p c B₀ ε R := fun h => hEx (Or.inr h)
  obtain ⟨hhalfOf, hspan⟩ := t18pdb_not_badL_gen hbad
  have hmac : ∀ a c' : Space p.d, cubicalRadius a = 11 * R / 8 → cubicalRadius c' = 13 * R / 8 →
      ENNReal.ofReal (ℓ * i11RawUnit p c R 0 ω) ≤ (D ω).toExtMetric (a, c') := by
    by_contra hc
    exact hMac hc
  have hshells : ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
      n₁ ≤ ((Finset.range N₁).filter fun kk => t18pdc3aShellGood (D ω).toExtMetric
        (cappedConstraint (0 : Space p.d) R) Cw bw (r₁ * R) w kk).card ∧
      n₂ ε ≤ ((Finset.range (N₂ ε)).filter fun kk => t18pdc3aShellGood (D ω).toExtMetric
        (cappedConstraint (0 : Space p.d) R) Cw bw (r₁ * R) w kk).card := by
    by_contra hc
    exact hShell hc
  -- the unit and the window
  have hS : 0 < i11RawUnit p c R 0 ω := mul_pos (hcpos R hR) (Real.exp_pos _)
  have hW16 : 16 ≤ (scaleWin ε R).ncard := by
    have hεN : ε < (64 : ℝ) ^ (-((15 : ℝ) + 1)) := by
      refine hε.2.trans_le (hεMax16.trans_eq ?_)
      norm_num
    have h15 := scaleWin_long (N := 15) hε0 hε64 hR hεN
    have : 15 < (scaleWin ε R).ncard := by exact_mod_cast h15
    omega
  have hdens' : T18PDbMarginalDenseAt G ε R :=
    t18pdb_marginalDense_of_scaleDensity hε0 hR hθ14 hmarg (by omega) hdens
  -- the common path
  have hx0 : cubicalRadius (x : Space p.d) ≤ 5 * R / 4 := hband₁ R hR e.1
  have hyL : 7 * R / 4 ≤ cubicalRadius (y : Space p.d) := hband₂ R hR e.2
  have hxy : (x : Space p.d) ≠ y := by
    intro hxy'
    rw [hxy'] at hx0
    linarith
  have hfin : (D ω).toExtMetric.internal K (x, y) < ⊤ := lt_of_le_of_lt hcap ENNReal.ofReal_lt_top
  have hSelRel := fun g => hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2) g
  obtain ⟨Q, hQP, hgeo, hunit, hcont, hQ0, hQL, hL⟩ :=
    t18c4_commonPath_geodesic p D (Sel R e) x y hxy hSelRel hgood.1.1 hfin
  set L := s18CommonLength D K x y ω with hLdef
  have hcapR : L ≤ Lcap * i11RawUnit p c R 0 ω := by
    have h1 : L ≤ (AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω := by
      rw [hLdef, s18CommonLength]
      exact ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (by have := le_max_right (ε ^ (B₀ + 1) / (8 * C)) 0
                        unfold s18RecEta; linarith) hS.le) hcap
    exact h1.trans (mul_le_mul_of_nonneg_right (hLcapη ε hε) hS.le)
  -- the working crossing (R-W's second clause, `gOf = id`)
  have hWork : T18PDc3aWorkCrossing (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) (Work ω)
      (fun _ z => z) aH := by
    intro z j hz
    refine ⟨?_, (hWorkR4 ω z j hz).2.1⟩
    have h0 : cubicalRadius (z - z) = 0 := by
      rw [sub_self]; unfold cubicalRadius; simp
    rw [h0]
    positivity
  -- D3a's label geometry along the common path
  obtain ⟨u, v, hu0, huv, hvL, hℓuv, hbandUV, hlabels⟩ :=
    t18pdc3a_labelGeometry (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) (Work ω)
      (fun _ z => z) G (AH := AUp) (n₂ := n₂ ε) (N₂ := N₂ ε) hR hε0 hε8 hS hCw hbw
      (mul_pos hr₁ hR) (by nlinarith) hρ98
      (by rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hρr hR.le) hocc hW16 Q hgeo
      hunit hcont (by rw [hQ0]; exact hx0) (by rw [hQL]; exact hyL) hcapR hdens' (hhalfOf hdens')
      hspan hWork hmac (fun w h1 h2 => (hshells w h1 h2).1) (fun w h1 h2 => (hshells w h1 h2).2)
  -- the per-realization link
  have hlen : ∀ a ∈ Icc 0 L, ∀ c' ∈ Icc 0 L, a ≤ c' →
      (D ω).toExtMetric ((fun τ => (Q τ : Space p.d)) a, (fun τ => (Q τ : Space p.d)) c') ≤
        ENNReal.ofReal (c' - a) := by
    intro a ha c' hc' hac
    calc (D ω).toExtMetric ((fun τ => (Q τ : Space p.d)) a, (fun τ => (Q τ : Space p.d)) c')
        ≤ (D ω).toExtMetric.len (fun τ => (Q τ : Space p.d)) a c' :=
          ExtMetric.le_len (D ω).toExtMetric (fun τ => (Q τ : Space p.d)) hac
      _ = ENNReal.ofReal (c' - a) := S15.len_eq_of_hasUnitSpeedOn hunit ha.1 hac hc'.2
  have hgrid' : ∀ t j g kk, T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω)
      (Work ω) (fun _ z => z) G aH AUp ε R Cw bw (r₁ * R) (N₂ ε) (n₂ ε)
      (fun τ => (Q τ : Space p.d)) L u v t j g →
      ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, kk) →
      (∀ k' < kk, ω ∉ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (g, j, k')) →
      ((g, j, kk) : T18C4Lab p.d) ∈ grid ε R e (t18pdc3cKey ε R (i11RawUnit p c R 0 ω) (j + 1)
        (t18pdc3cColor M (idx (j, g))) (profL (g, j, kk))
        (i11RawUnit p c ((64 : ℝ) ^ (j + 1)) g ω)) := by
    intro t j g kk hG hc hmin
    obtain ⟨⟨hjG, hj1, z, hz, hzg⟩, -, -, -, -, -, hRg, hg2, -⟩ := hG
    have hzg' : z = g := hzg
    subst hzg'
    exact hgridD ε R e ω z j kk hjG hj1 hRg hg2 hz hc hmin
  have hQeq : (fun τ => (Q τ : Space p.d)) = s18CommonUnitPath D (Sel R e) K x y ω := funext hQP
  have key := t18pdc3c_hlabCR_atC4 p D E ω R k r f (Sel R e) x y M J
    (fun b Z => F ε R e b Z.card Z) c θb bA U c₁ κ C (ε ^ (B₀ + 1)) aD Θ aH Ha αa βa (Work ω) G
    (AH := AUp) (Cw := Cw) (bw := bw) (r₀ := r₁ * R) (N := N₂ ε) (n := n₂ ε)
    (fun τ => (Q τ : Space p.d)) (L := L) (u := u) (v := v) (grid ε R e) profL idx mesh
    (B₀ := B₀) (θ₀ := θ₀) (ℓ₀ := ℓ) (v₀ := v₀) (Lcap := Lcap) (wm := wm) (a := a) (Ccmp := C)
    (Lc := L)
    (hWorkR4 ω) (hWorkSite ω) hu0 huv hvL hcont hbandUV hlabels hlen hLo hgrid' hB₀ hθ₀ hε0 hεe hε32 hR
    haH hCw hcapR
    (by
      rw [mul_div_right_comm, ← mul_assoc]
      have h2 : 2 * ε ≤ r₁ / bw ^ N₂ ε := le_trans (by nlinarith) (hwinr ε hε)
      exact mul_le_mul_of_nonneg_right h2 hR.le)
    (hwin ε hε) hAUp hS hℓ hℓuv hv₀ hmesh hsep ha (hℓuv.trans (by linarith))
    (hsmallk ε hε) (hsmallN ε hε) (hsmallE ε hε) (hsmallθ ε hε)
    (by rw [hQeq]; exact hbuild Sel hSel ε hε R hR hdens ω hω hbadEx hgood e he hcap hnm u v)
  exact key


/-! ## The survivor outputs lie in event 3 -/

/-- **The survivor clause with outputs in `i11FullOutputEvent3`** (QAUDIT-9 §H2.3(3)): R6-F4Record's
`s18_hsurvL_of_coreRWSPdC4` applied to the clause of `t18pdc3c_hlabCR_of_buildC4`. At every antecedent
of the record, a menu pair, a bin and labels `S0 ⊆ grid` with the count (13.26), and a survivor scene
whose outputs lie in `s18RecordEvent4` (event 3: the cap passed through from the near-maximal event,
each label's crossing moved to the discounted field by lemma L1, the certificate from `Work`'s
clause (a)). Extra record data: `0 ≤ c`, `0 < C`, continuous bumps, and each bump inside the inner
hole of its own middle shell (`hsuppR`). -/
theorem t18pdc3c_survivorEvent3_of_buildC4 (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (hcpos : ∀ R, 0 < R → 0 < c R) (AUp ARev pRev : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    -- T08-GA's menu bands
    (hband₁ : ∀ R, 0 < R → ∀ q, cubicalRadius (pt₁ R q) ≤ 5 * R / 4)
    (hband₂ : ∀ R, 0 < R → ∀ q, 7 * R / 4 ≤ cubicalRadius (pt₂ R q))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (r k : ℕ) (θ v₀ κ : ℝ)
    (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ) (c₁ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aD : ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (q₀ Lcap ρ : ℝ)
    -- R-Ex's constants (`r₀ = r₁ R`; depth two grows with `ε`)
    (ℓ Cw bw r₁ : ℝ) (n₁ N₁ : ℕ) (n₂ N₂ : ℝ → ℕ)
    -- R-W: `Work` is R-W's predicate, at lattice sites; grid design
    (aH Ha αa βa : ℝ)
    (hWorkR4 : ∀ ω z j, Work ω z j → t18WorkR4 p D E c aH Ha αa βa Θ ω z j)
    (idx : ℤ × Space p.d → Fin p.d → ℤ) (mesh : ℤ → ℝ)
    (hWorkSite : ∀ ω z j, Work ω z j → z = gridPoint (mesh (j + 1)) (idx (j, z)))
    (profL : T18C4Lab p.d → Fin J)
    (hgridD : ∀ ε R e ω (z : Space p.d) (j : ℤ) (kk : ℕ),
      j ∈ scaleWin ε R ∩ t18pdbGoodLevels p q₀ Work → j + 1 ∈ scaleWin ε R →
      R ≤ cubicalRadius z → cubicalRadius z ≤ 2 * R → Work ω z j →
      ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (z, j, kk) →
      (∀ k' < kk, ω ∉ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) (z, j, k')) →
      ((z, j, kk) : T18C4Lab p.d) ∈ grid ε R e (t18pdc3cKey ε R (i11RawUnit p c R 0 ω) (j + 1)
        (t18pdc3cColor M (idx (j, z))) (profL (z, j, kk))
        (i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω)))
    -- constants of D3a
    (hθ14 : 1 / 4 < θ) (hεMax : εMax₀ ≤ 1 / 64) (hεMax16 : εMax₀ ≤ (64 : ℝ) ^ (-(16 : ℝ)))
    (hCw : 0 ≤ Cw) (hbw : 1 < bw) (hr₁ : 0 < r₁) (hbr₁ : bw * r₁ ≤ 1 / 16) (hρ98 : ρ ≤ 9 / 8)
    (hρr : ρ ≤ r₁ / bw ^ N₁) (hocc : (Cw / (1 + Cw)) ^ n₁ * Lcap < ℓ / 4)
    (hLcapη : ∀ ε ∈ Ioo 0 εMax₀, AUp + 2 * s18RecEta B₀ C ε ≤ Lcap)
    -- constants of D3c
    (hB₀ : 0 ≤ B₀) (hθ₀ : 0 ≤ θ₀) (haH : 0 < aH) (hAUp : 0 < AUp) (hℓ : 0 < ℓ)
    (hv₀ : v₀ ≤ ℓ / (12 * AUp * t18pdc3cCB (Fintype.card (Fin p.d → ZMod M)) J B₀))
    {wm a : ℝ} (hmesh : ∀ j, 0 < mesh j) (hsep : ∀ j, 2 * wm * (64 : ℝ) ^ j < M * mesh j)
    (ha : 0 < a)
    (Kw : ℝ) (hKw : 2 ≤ Kw) (hwinr : ∀ ε ∈ Ioo 0 εMax₀, Kw * ε ≤ r₁ / bw ^ N₂ ε)
    (hwin : ∀ ε ∈ Ioo 0 εMax₀, (Cw / (1 + Cw)) ^ n₂ ε * Lcap ≤ aH * ε ^ θ₀)
    (hsmallk : ∀ ε ∈ Ioo 0 εMax₀, 2 * k * ε ^ θ₀ * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallN : ∀ ε ∈ Ioo 0 εMax₀, (2 * ((Cw / (1 + Cw)) ^ n₂ ε * Lcap) / a *
      ((k * (k - 1) : ℕ) : ℝ) + ε ^ θ₀) * (Real.log ε⁻¹) ^ 2 ≤ v₀)
    (hsmallE : ∀ ε ∈ Ioo 0 εMax₀, 2 * ε ≤ C * (a / 2) / 4)
    (hsmallθ : ∀ ε ∈ Ioo 0 εMax₀, a / 2 * k * ε ^ θ₀ ≤ ℓ)
    -- the named inputs: Lemma 13.28's marginal and the core builder
    (hmarg : T18PDbMarginalBound p q₀ Work (t18pdaProfLevels p D E c ARev pRev σ))
    (hbuild : T18PDc3cCoreBuilderFieldC4 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J
      θ₀ grid f U F σ r k θ v₀ κ θb bA c₁ εMax₀ Θ aD Work (t18pdbGoodLevels p q₀ Work) Lcap ρ
      (fun ε R => t18ExR4 p D c ℓ Cw bw (r₁ * R) n₁ (n₂ ε) N₁ (N₂ ε) B₀ ε R)
      aH Ha αa βa Cw bw r₁ n₂ N₂ profL wm a)
    (hc : ∀ r, 0 ≤ c r) (hC : 0 < C) (hf : ∀ i, Continuous (f i))
    (hsuppR : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - t18c4zR i) < t18c4radR i}) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work (t18pdbGoodLevels p q₀ Work) AUp Lcap ρ
          ε R ∪ t18ExR4 p D c ℓ Cw bw (r₁ * R) n₁ (n₂ ε) N₁ (N₂ ε) B₀ ε R →
        ω ∈ s18GoodSet p D E C →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε, ∃ S0 : Finset (T18C4Lab p.d),
          S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
          Nonempty (S18SurvivorSceneAVisE (i11Metric D ω) (i11Metric E ω)
            (cappedConstraint (0 : Space p.d) R) S0 k r (assemblyQ b)
            (fun Z => ω ∈ s18RecordEvent4 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp t18c4zR
              t18c4radR aD (t18c4Θ Θ) ε R e b Z.card Z)) := by
  have hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2 := by
    intro ε _ R hR e _ he
    have h1 := hband₁ R hR e.1
    have h2 := hband₂ R hR e.2
    rw [he] at h1
    linarith
  exact s18_hsurvL_of_coreRWSPdC4 p c hc hC pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀
    (Fintype.card (Fin p.d → ZMod M)) J θ₀ grid f hf U F (t18pdaProfLevels p D E c ARev pRev σ) r k
    θ v₀ κ θb bA c₁ εMax₀
    (fun ε R => t18pdbBadL (i11Metric D) (i11RawUnit p c) Work (t18pdbGoodLevels p q₀ Work) AUp Lcap
      ρ ε R ∪ t18ExR4 p D c ℓ Cw bw (r₁ * R) n₁ (n₂ ε) N₁ (N₂ ε) B₀ ε R)
    hxy AUp t18c4zR t18c4radR hsuppR aD (t18c4Θ Θ)
    (t18pdc3c_hlabCR_of_buildC4 p D E c hcpos AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ hband₁ hband₂ Wm₁ Wm₂
      C B₀ M J θ₀ grid f U F σ r k θ v₀ κ θb bA c₁ εMax₀ Θ aD Work q₀ Lcap ρ ℓ Cw bw r₁ n₁ N₁ n₂ N₂
      aH Ha αa βa hWorkR4 idx mesh hWorkSite profL hgridD hθ14 hεMax hεMax16 hCw hbw hr₁ hbr₁ hρ98
      hρr hocc hLcapη hB₀ hθ₀ haH hAUp hℓ hv₀ hmesh hsep ha Kw hKw hwinr hwin hsmallk hsmallN
      hsmallE hsmallθ hmarg hbuild)

end PositiveQMetric

end

#print axioms PositiveQMetric.t18c4_cert_of_work
#print axioms PositiveQMetric.t18c4K_spec
#print axioms PositiveQMetric.t18c4K_lt
#print axioms PositiveQMetric.t18c4lab_injective
#print axioms PositiveQMetric.t18pdc3c_hlabCR_atC4
#print axioms PositiveQMetric.t18c4_commonPath_geodesic
#print axioms PositiveQMetric.t18c4_lt_exp_neg_one
#print axioms PositiveQMetric.t18pdc3c_hlabCR_of_buildC4
#print axioms PositiveQMetric.t18pdc3c_survivorEvent3_of_buildC4
