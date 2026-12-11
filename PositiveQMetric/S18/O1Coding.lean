import PositiveQMetric.S18.O1CodingTop
import PositiveQMetric.S18.O1CodingReg
import PositiveQMetric.S18.O1N47c

/-!
# O1-Coding: Lemma 13.26 at the limit on the relaxed menu (`O1N47cCodingAt`)

**Target.** `O1N47cCodingAt p K₀ c₁ c* C T` (`S18/O1N47c.lean`) asks for a countable family `T.codes` such that:
* every code is good (`O1N47bCodeOK`);
* every regular limit `y ∈ o1n47cRegLim` with a construction certificate is covered by some code. The construction
  certificate (`o1persGoodP`) is the output of `O1PersCoreInputI` on the relaxed menu: a persistable certificate
  with Lemma 13.23's datum `o1n47cInsLim T C`. The covering code's certificate must be a persistable certificate of
  `y` on the relaxed menu, with comparison constants inside `(c*, C)` and the datum `o1n47cInsLim T C`.

**Route (no rounding).**
1. *Regularization* (`o1coding_regularize`, `S18/O1CodingReg.lean`). The construction certificate of a regular
   limit becomes a GOOD code that still works at that limit.
2. *Persistence* (`o1coding_cert_persist`, `o1coding_ins_persist`, `S18/O1CodingPers.lean`). A code working at a
   regular limit `y₀` works at every regular limit `y` close to `y₀` in the sense of `O1CfgConv`. Regular limits
   have length metrics (S11's geodesic input) and bounded balls, which is all the recovery needs.
3. *Countable selection* (`o1coding_lindelof`, `S18/O1CodingTop.lean`). `O1CfgConv` is convergence in a
   second-countable space of coordinates, so countably many regular limits suffice.

**The one remaining condition is necessary.** The family must contain at least one good code even when no regular
limit has a construction certificate. So `∃ codes, O1N47cCodingAt …` is EQUIVALENT to the existence of one good
code (`o1n47cCoding_iff`). One good code exists as soon as one regular limit has a construction certificate
(`o1n47cCoding_ok_of_mem`).

* `o1codingS` — the regular limits with a construction certificate.
* `O1CodingWorks` — a code works at a configuration.
* `o1coding_works_persist` — persistence of a working code along convergent regular limits.
* `o1coding_code_at` — a good working code at each point of `o1codingS`.
* **`o1n47cCoding_holds`** — `∃ codes, O1N47cCodingAt p K₀ c₁ c* C {T with codes := codes}`, given one good code.
* `o1n47cCoding_iff`, `o1n47cCoding_ok_of_mem`, `o1n47cCoding_holds_of_mem`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

variable {p : Parameters} {K₀ : T18C7Consts}

/-- **The regular limits with a construction certificate** (the hypothesis of `O1N47cCodingAt.complete`). -/
def o1codingS (K₀ : T18C7Consts) (c₁ cstar C : ℝ) (T : O1N47bData p K₀) : Set (O1Cfg p.d) :=
  {y | y ∈ o1n47cRegLim K₀ c₁ cstar C T ∧ ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧
    y ∈ o1persGoodP K₀ p.ξ.1 c₁ (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0 cstar C
      (o1n47cInsLim T C) Λ κ}

/-- **A code works at a configuration**: its certificate is a persistable certificate of the configuration on the
relaxed menu (some room `κ' > 0`), with Lemma 13.23's datum at the code's unit label. -/
def O1CodingWorks (T : O1N47bData p K₀) (c₁ C : ℝ) (y : O1Cfg p.d) (k : O1N47bCode p.d) : Prop :=
  ∃ κ' : ℝ, 0 < κ' ∧
    Nonempty (O1PersCert y.A y.B k.cert (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m)
      (fun i => y.bit i = true) T.C0 κ') ∧
    o1n47cInsLim T C y k.cert (o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ k.τ 0 1)

/-- The regularity of a regular limit used by persistence: `B` is a length metric with bounded balls, rational
density at nonsingular points, and a continuous coordinate map. -/
theorem o1coding_regLim_facts {c₁ cstar C : ℝ} {T : O1N47bData p K₀} {y : O1Cfg p.d}
    (h : y ∈ o1n47cRegLim K₀ c₁ cstar C T) :
    y.B.toExtMetric.IsLength ∧ (∀ x : Space p.d, Bornology.IsBounded {z : Space p.d | y.B (z, x) ≤ 1}) ∧
      (∀ x : Space p.d, y.B.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
        ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin p.d → ℚ,
          dist (HigherDimLFPP.ratPt q) x < r ∧ y.B (x, HigherDimLFPP.ratPt q) < θ) ∧
      Continuous y.B.toExtMetric.val := by
  obtain ⟨⟨-, hbB, hdB⟩, hRB, -⟩ := h
  exact ⟨o1coding_isLength hRB.frame.2.2.2.1, o1persN47_balls hbB, o1persN47_dens hdB, hRB.frame.1⟩

/-- **A working code persists along convergent regular limits.** -/
theorem o1coding_works_persist {c₁ cstar C : ℝ} {T : O1N47bData p K₀} {y : ℕ → O1Cfg p.d} {y₀ : O1Cfg p.d}
    (hconv : O1CfgConv y y₀) (hS : ∀ n, y n ∈ o1n47cRegLim K₀ c₁ cstar C T)
    (h₀ : y₀ ∈ o1n47cRegLim K₀ c₁ cstar C T) {k : O1N47bCode p.d} (hw : O1CodingWorks T c₁ C y₀ k) :
    ∀ᶠ n in atTop, O1CodingWorks T c₁ C (y n) k := by
  obtain ⟨κ', hκ', ⟨pc⟩, ⟨X⟩⟩ := hw
  have hLen : ∀ n, (y n).B.toExtMetric.IsLength := fun n => (o1coding_regLim_facts (hS n)).1
  have hballs := fun n => (o1coding_regLim_facts (hS n)).2.1
  obtain ⟨-, hbounded, hdens, -⟩ := o1coding_regLim_facts h₀
  filter_upwards [o1coding_cert_persist hconv (fun i => i) pc (o1pers3_IO T.m) hLen hballs hbounded hdens,
    o1coding_ins_persist hconv X (o1pers3_IO T.m) hLen hballs hbounded hdens] with n h1 h2
  exact ⟨κ' / 2, half_pos hκ', h1, h2⟩

/-- **A good working code at every regular limit with a construction certificate** (`o1coding_regularize`): good,
with comparison constants inside `(c*, C)`. -/
theorem o1coding_code_at (c₁ cstar C : ℝ) (T : O1N47bData p K₀) {y : O1Cfg p.d}
    (hy : y ∈ o1codingS K₀ c₁ cstar C T) :
    ∃ k : O1N47bCode p.d, O1N47bCodeOK p K₀ c₁ k ∧ 0 < k.cert.cstar ∧ k.cert.cstar ≤ cstar ∧
      C ≤ k.cert.C ∧ O1CodingWorks T c₁ C y k := by
  obtain ⟨hReg, Λ, κ, -, hκ, τ, cert, eX, hbnd, hcw, hslack, hmargin, -, ⟨pc⟩, hcs0, hcs, hCs, ⟨X⟩⟩ := hy
  obtain ⟨cert', hcs', hC', hok, hpc', hX'⟩ := o1coding_regularize p K₀ c₁ (o1pers3In T.m) (o1pers3Out T.m)
    (o1pers3Work T.m) (fun i => i) T.C0 C y (o1coding_regLim_facts hReg).2.2.2 hκ hbnd hcw hslack hmargin pc X
  refine ⟨⟨τ, cert', Λ, κ⟩, hok, ?_, ?_, ?_, κ, hκ, hpc', hX'⟩
  · show 0 < cert'.cstar
    rw [hcs']; exact hcs0
  · show cert'.cstar ≤ cstar
    rw [hcs']; exact hcs
  · show C ≤ cert'.C
    rw [hC']; exact hCs

/-- **O1-Coding: Lemma 13.26 at the limit on the relaxed menu, PROVED given one good code.** For the data `T`
(its own `codes` are ignored) there is a countable family of codes satisfying `O1N47cCodingAt`. -/
theorem o1n47cCoding_holds (c₁ cstar C : ℝ) (T : O1N47bData p K₀)
    (h0 : ∃ k₀ : O1N47bCode p.d, O1N47bCodeOK p K₀ c₁ k₀) :
    ∃ codes : ℕ → O1N47bCode p.d, O1N47cCodingAt p K₀ c₁ cstar C {T with codes := codes} := by
  classical
  obtain ⟨k₀, hk₀⟩ := h0
  have : Nonempty (O1N47bCode p.d) := ⟨k₀⟩
  have hcode : ∀ y ∈ o1codingS K₀ c₁ cstar C T, ∃ k : O1N47bCode p.d, O1N47bCodeOK p K₀ c₁ k ∧
      0 < k.cert.cstar ∧ k.cert.cstar ≤ cstar ∧ C ≤ k.cert.C ∧ O1CodingWorks T c₁ C y k :=
    fun y hy => o1coding_code_at c₁ cstar C T hy
  choose! kf hkf using hcode
  -- countably many regular limits suffice (Lindelöf in the coordinates of `O1CfgConv`)
  obtain ⟨Tc, hTc, hTS, hcov⟩ := o1coding_lindelof o1codingΦ (o1codingS K₀ c₁ cstar C T)
    (fun y₀ y => O1CodingWorks T c₁ C y (kf y₀))
    (fun y₀ hy₀ x hxS hx => o1coding_works_persist (o1coding_conv hx) (fun n => (hxS n).1) hy₀.1
      (hkf y₀ hy₀).2.2.2.2)
  -- enumerate their codes, with one good code added
  obtain ⟨g, hg⟩ := ((hTc.image kf).insert k₀).exists_eq_range (insert_nonempty _ _)
  have hgood : ∀ n, O1N47bCodeOK p K₀ c₁ (g n) := fun n => by
    have hn : g n ∈ insert k₀ (kf '' Tc) := hg ▸ mem_range_self n
    rcases hn with h | ⟨y₀, hy₀, h⟩
    · rw [h]; exact hk₀
    · rw [← h]; exact (hkf y₀ (hTS hy₀)).1
  refine ⟨g, ⟨hgood, ?_⟩⟩
  intro y Λ κ hReg hΛ hκ hgoodP
  obtain ⟨y₀, hy₀, hw⟩ := hcov y ⟨hReg, Λ, κ, hΛ, hκ, hgoodP⟩
  have hmem : kf y₀ ∈ range g := hg ▸ mem_insert_of_mem _ ⟨y₀, hy₀, rfl⟩
  obtain ⟨n, hn⟩ := hmem
  obtain ⟨-, hcs0, hcs, hCs, -⟩ := hkf y₀ (hTS hy₀)
  obtain ⟨κ', hκ', hpc, hX⟩ := hw
  refine ⟨n, κ', hκ', ?_⟩
  show 0 < (g n).cert.cstar ∧ (g n).cert.cstar ≤ cstar ∧ C ≤ (g n).cert.C ∧
    Nonempty (O1PersCert y.A y.B (g n).cert (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m)
      (fun i => y.bit i = true) T.C0 κ') ∧
    o1n47cInsLim T C y (g n).cert (o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ (g n).τ 0 1)
  rw [hn]
  exact ⟨hcs0, hcs, hCs, hpc, hX⟩

/-- **The one good code is necessary and sufficient**: a family satisfying `O1N47cCodingAt` exists iff one good
code exists. -/
theorem o1n47cCoding_iff (c₁ cstar C : ℝ) (T : O1N47bData p K₀) :
    (∃ codes : ℕ → O1N47bCode p.d, O1N47cCodingAt p K₀ c₁ cstar C {T with codes := codes}) ↔
      ∃ k₀ : O1N47bCode p.d, O1N47bCodeOK p K₀ c₁ k₀ :=
  ⟨fun ⟨_, h⟩ => ⟨_, h.ok 0⟩, o1n47cCoding_holds c₁ cstar C T⟩

/-- **One good code exists as soon as one regular limit has a construction certificate** (regularization). -/
theorem o1n47cCoding_ok_of_mem (c₁ cstar C : ℝ) (T : O1N47bData p K₀) {y : O1Cfg p.d} {Λ κ : ℝ}
    (hReg : y ∈ o1n47cRegLim K₀ c₁ cstar C T) (hΛ : 0 < Λ) (hκ : 0 < κ)
    (hgood : y ∈ o1persGoodP K₀ p.ξ.1 c₁ (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0
      cstar C (o1n47cInsLim T C) Λ κ) :
    ∃ k₀ : O1N47bCode p.d, O1N47bCodeOK p K₀ c₁ k₀ := by
  obtain ⟨k, hk, -⟩ := o1coding_code_at c₁ cstar C T ⟨hReg, Λ, κ, hΛ, hκ, hgood⟩
  exact ⟨k, hk⟩

/-- **`O1N47cCodingAt` with no hypothesis** once one regular limit has a construction certificate (for instance
from `O1PersCoreInputI` at one point of `o1n47cRegLim`). -/
theorem o1n47cCoding_holds_of_mem (c₁ cstar C : ℝ) (T : O1N47bData p K₀) {y : O1Cfg p.d} {Λ κ : ℝ}
    (hReg : y ∈ o1n47cRegLim K₀ c₁ cstar C T) (hΛ : 0 < Λ) (hκ : 0 < κ)
    (hgood : y ∈ o1persGoodP K₀ p.ξ.1 c₁ (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0
      cstar C (o1n47cInsLim T C) Λ κ) :
    ∃ codes : ℕ → O1N47bCode p.d, O1N47cCodingAt p K₀ c₁ cstar C {T with codes := codes} :=
  o1n47cCoding_holds c₁ cstar C T (o1n47cCoding_ok_of_mem c₁ cstar C T hReg hΛ hκ hgood)

/-- **With the construction input** `O1PersCoreInputI`: the coding fact holds as soon as the relaxed regularity set
is nonempty. If it is empty, `complete` is vacuous and only one good code is needed (`o1n47cCoding_iff`). -/
theorem o1n47cCoding_holds_P (HP : O1PersCoreInputI p) (c₁ cstar C : ℝ) (T : O1N47bData p K₀)
    (hne : (o1n47cRegLim K₀ c₁ cstar C T).Nonempty) :
    ∃ codes : ℕ → O1N47bCode p.d, O1N47cCodingAt p K₀ c₁ cstar C {T with codes := codes} := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨Λ, κ, hΛ, hκ, hgood⟩ :=
    HP K₀ c₁ cstar C T.N (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0 y hy.2.1 hy.2.2
  exact o1n47cCoding_holds_of_mem c₁ cstar C T hy hΛ hκ hgood

end PositiveQMetric

#print axioms PositiveQMetric.o1coding_regLim_facts
#print axioms PositiveQMetric.o1coding_works_persist
#print axioms PositiveQMetric.o1coding_code_at
#print axioms PositiveQMetric.o1n47cCoding_holds
#print axioms PositiveQMetric.o1n47cCoding_iff
#print axioms PositiveQMetric.o1n47cCoding_ok_of_mem
#print axioms PositiveQMetric.o1n47cCoding_holds_of_mem
#print axioms PositiveQMetric.o1n47cCoding_holds_P
