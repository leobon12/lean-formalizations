import PositiveQMetric.S18.O1Pers4Ports

/-!
# O1-PersP, part 3: the corrected N4.5(a) facts `O1N47cRegFacts` (`o1n47cReg_holds`)

The three fields of `O1N47cRegFacts` (`S18/O1N47cReg.lean`):
* `ports`: PROVED, with the menu bound fixed before the coupling (`o1pers4_ports`, part 2).
* `closed`: PROVED (`o1pers4_closed`). The approximant set `T.SK` is O1-Pers's bit-only density with a radius
  floor on a locally finite menu (`O1Pers3Dens`, `O1Pers3LocFin`). The density passes to the limit
  (`o1pers3_dens_closed`). The connectors pass from the approximants' regularity on the cube menu to the relaxed
  menu (`o1pers3_conn_limit`, margin `ρ/16`).
* `hard` (`hS`): the original pair's bound for that density set. `o1n47cReg_holds` takes it as given, in exactly
  the field's form. `o1n47cReg_holds_dens` derives it from ONE named input, `O1Pers4DensInput`. That input is
  Lemma 2.9's annular density for the success bits of the unit configurations, at the relaxed geometry, with a
  radius floor on a locally finite rational menu, at every placement. It is the analogue of O1-Ann's
  `O1AnnularInput` for all points, numbers and scales at once.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15 S11

variable {p : Parameters} {K₀ : T18C7Consts}

/-! ## §1. `closed` -/

/-- **`O1N47cRegFacts.closed`, proved**: if `T.SK` lies in the bit-only density set with a positive radius floor on a
locally finite menu, infinitely many regular approximants in `T.SK` give the limit the retained-annulus data on the
relaxed menu. -/
theorem o1pers4_closed (T : O1N47bData p K₀) (cstar C : ℝ) (hm : O1Pers3LocFin T.m)
    (φ : Space p.d → ℕ → ℝ → ℝ) (hφ : ∀ x N r, 0 < r → 0 < φ x N r)
    (hSK : T.SK ⊆ {y | O1Pers3Dens T.m φ y.bit}) (y : ℕ → O1Cfg p.d) (yinf : O1Cfg p.d)
    (hconv : O1CfgConv y yinf) (hAS : ∀ k, y k ∈ o1n47bRegAS T cstar C)
    (hL0 : yinf ∈ (o1pers2Lim0 : Set (O1Cfg p.d))) (hfr : ∃ᶠ k in atTop, y k ∈ T.SK) :
    O1CfgAnnRet (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0 yinf := by
  obtain ⟨⟨-, hbB, hdB⟩, -⟩ := hL0
  exact ⟨o1pers3_IO T.m, o1pers3_band T.m,
    o1pers3_dens_closed hconv T.m hm φ hφ (hfr.mono fun k hk => hSK hk),
    o1pers3_conn_limit hconv T.m T.C0 (fun k => (hAS k).1) (fun k => (hAS k).2.2.1) (fun k => (hAS k).2.2.2.2)
      hbB hdB⟩

/-! ## §2. `O1N47cRegFacts` from the approximant bound -/

/-- **`o1n47cReg_holds`: the corrected N4.5(a) facts.** For every port budget `ηp > 0` there is a menu bound `N₀`
(depending only on `p, K₀, c*, C, ηp`) such that every assembly datum `T` with `N₀ ≤ T.N`, a locally finite menu, an
approximant set inside the bit-only density set with a positive radius floor, and the original pair's bound `hS` for
that set (`O1N47bHardAt`) satisfies `O1N47cRegFacts` (ports and closedness PROVED). -/
theorem o1n47cReg_holds (p : Parameters) (hQ : 0 < Q p) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ : ℝ)
    (K₀ : T18C7Consts) (cstar C : ℝ) (hcs : 0 < cstar) {ηp : ℝ} (hηp : 0 < ηp) :
    ∃ N₀ : ℕ, ∀ T : O1N47bData p K₀, N₀ ≤ T.N → O1Pers3LocFin T.m →
      ∀ φ : Space p.d → ℕ → ℝ → ℝ, (∀ x N r, 0 < r → 0 < φ x N r) →
      T.SK ⊆ {y | O1Pers3Dens T.m φ y.bit} → 0 ≤ T.ηc → O1N47bHardAt p D E c ARev pRev b₂ T →
      O1N47cRegFacts p D E c c₁ ARev pRev b₂ cstar C T ηp := by
  obtain ⟨N₀, hN₀⟩ := o1pers4_ports p hQ K₀ c₁ cstar C hcs hηp
  refine ⟨N₀, fun T hN hm φ hφ hSK hηc hhard => ⟨hηc, hηp.le, hhard, ?_, ?_⟩⟩
  · intro y yinf hconv hAS hL0 hfr
    exact o1pers4_closed T cstar C hm φ hφ hSK y yinf hconv hAS hL0 hfr
  · intro D' E' hD' hD'p hE' hE'p θ hθ
    exact hN₀ T.N hN hD' hD'p hE' hE'p θ hθ

/-! ## §3. `hS` from Lemma 2.9's density at the relaxed geometry (the one named input) -/

/-- **Named input (`hS`; Lemma 2.9's annular density of the success bits at the relaxed geometry).** For every anchor
pattern there are success constants `(a, C₀, H)` such that, for every failure `ηc > 0`, some locally finite rational
menu `m` and positive radius floor `φ` make the unit configuration of the field satisfy
the bit-only relaxed density `O1Pers3Dens m φ` (at every point, number and scale, `N` successful menu annuli of radius
`≥ φ` whose relaxed holes contain the point and whose relaxed working sets are disjoint and near the point), except
with probability `≤ ηc`, at every placement `(w, 64^J)` (the levels the assembly uses). O1-Ann's `O1AnnularInput`
is the windowed, unrelaxed analogue. -/
def O1Pers4DensInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) : Prop :=
  ∀ E0 : Finset (Space p.d), E0.Nonempty → (∀ e ∈ E0, 1 / 2 < cubicalRadius e ∧ cubicalRadius e < 3) →
    ∃ a C₀ H : ℝ, 0 < a ∧ 0 ≤ C₀ ∧ 0 ≤ H ∧ ∀ ηc : ℝ, 0 < ηc →
      ∃ (m : ℕ → RationalCube p.d) (φ : Space p.d → ℕ → ℝ → ℝ), O1Pers3LocFin m ∧
        (∀ x N r, 0 < r → 0 < φ x N r) ∧ ∀ (J : ℤ) (w : Space p.d),
          i11Law p {h | ¬ O1Pers3Dens m φ
            (o1cfgAt p D E c (o1persMenuAnn m) E0 a C₀ H ((64 : ℝ) ^ J) w h).bit} ≤ ENNReal.ofReal ηc

/-- **`o1n47cReg_holds_dens`: the corrected N4.5(a) facts from the density input.** Given an anchor pattern, the
input supplies the success constants; given the budgets `ηc, ηp > 0`, it supplies the menu, the floor and the menu
bound. Every assembly datum built from them (`T.m = m`, `T.E0 = E0`, `(T.a, T.C₀, T.H) = (a, C₀, H)`,
`T.SK` = the density set, `T.ηc = ηc`, `N₀ ≤ T.N`) satisfies `O1N47cRegFacts`. -/
theorem o1n47cReg_holds_dens (p : Parameters) (hQ : 0 < Q p) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ : ℝ)
    (K₀ : T18C7Consts) (cstar C : ℝ) (hcs : 0 < cstar) (HD : O1Pers4DensInput p D E c)
    (E0 : Finset (Space p.d)) (hE0 : E0.Nonempty) (hE0r : ∀ e ∈ E0, 1 / 2 < cubicalRadius e ∧ cubicalRadius e < 3) :
    ∃ a C₀ H : ℝ, 0 < a ∧ 0 ≤ C₀ ∧ 0 ≤ H ∧ ∀ ηc : ℝ, 0 < ηc → ∀ ηp : ℝ, 0 < ηp →
      ∃ (m : ℕ → RationalCube p.d) (φ : Space p.d → ℕ → ℝ → ℝ) (N₀ : ℕ), O1Pers3LocFin m ∧
        (∀ x N r, 0 < r → 0 < φ x N r) ∧
        ∀ T : O1N47bData p K₀, T.m = m → T.E0 = E0 → T.a = a → T.C₀ = C₀ → T.H = H →
          T.SK = {y | O1Pers3Dens m φ y.bit} → T.ηc = ηc → N₀ ≤ T.N →
          O1N47cRegFacts p D E c c₁ ARev pRev b₂ cstar C T ηp := by
  obtain ⟨a, C₀, H, ha, hC₀, hH, Hd⟩ := HD E0 hE0 hE0r
  refine ⟨a, C₀, H, ha, hC₀, hH, fun ηc hηc ηp hηp => ?_⟩
  obtain ⟨m, φ, hm, hφ, hden⟩ := Hd ηc hηc
  obtain ⟨N₀, hN₀⟩ := o1n47cReg_holds p hQ D E c c₁ ARev pRev b₂ K₀ cstar C hcs hηp
  refine ⟨m, φ, N₀, hm, hφ, fun T hTm hTE0 hTa hTC hTH hTSK hTη hN => ?_⟩
  subst hTm hTE0 hTa hTC hTH hTη
  refine hN₀ T hN hm φ hφ (by rw [hTSK]) hηc.le ?_
  intro σ _ j _ z
  have e : {h | o1n47bCfg p D E c T σ j z h ∉ T.SK} =
      {h | ¬ O1Pers3Dens T.m φ (o1cfgAt p D E c (o1persMenuAnn T.m) T.E0 T.a T.C₀ T.H ((64 : ℝ) ^ (j + σ))
        (z + T.G.v (j + σ)) h).bit} := by
    rw [hTSK]
    rfl
  rw [e]
  exact hden (j + σ) _

/-! ## §4. Two pieces of the route to `O1Pers4DensInput`

O1-Ann's density (`o1ann_holds`) covers a point `x` by an annulus of radius `ρ = 2·64^j` centred within
`64^j/2 + 64^j/(16d)` of `x` (about `ρ/4`). That is too far for the relaxed working sets `ρ/4 < |·−c| < 4ρ` to be
disjoint across levels. One level up the covering is `ρ/32`-tight. Run Lemma 2.9 on the SHIFTED predicate
`(z, j) ↦ Work h z (j+1)`, whose locality is the same with `b` multiplied by `64` (`o1pers4_locality_shift`). At
that tightness the relaxed working sets of distinct levels are disjoint (`o1pers4_relaxed_disjoint`), and the point
lies in each relaxed hole. -/

/-- **Locality of the level-shifted working predicate**: `(z, j) ↦ Work h z (j+1)` is local with the outer constant
multiplied by `64`. -/
theorem o1pers4_locality_shift {a b : ℝ} (ha : 0 ≤ a) {Work : Distribution p.d → Space p.d → ℤ → Prop}
    (h : T18PDbWorkingLocality p a b Work) :
    T18PDbWorkingLocality p a (64 * b) (fun g z j => Work g z (j + 1)) := by
  obtain ⟨V, ρ, Good, hG, hV, hρ, hS, hmeas, hloc⟩ := h
  have hsub : ∀ (z : Space p.d) (j : ℤ), ann z (a * (64 : ℝ) ^ (j + 1)) (b * (64 : ℝ) ^ (j + 1)) ⊆
      ann z (a * (64 : ℝ) ^ j) (64 * b * (64 : ℝ) ^ j) := by
    intro z j x hx
    have hp : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
    have e : (64 : ℝ) ^ (j + 1) = 64 * (64 : ℝ) ^ j := by rw [zpow_add_one₀ (by norm_num)]; ring
    obtain ⟨h1, h2⟩ := hx
    rw [e] at h1 h2
    refine ⟨lt_of_le_of_lt ?_ h1, by linarith⟩
    nlinarith
  exact ⟨fun z j => V z (j + 1), fun z j => ρ z (j + 1), Good, hG, fun z j => (hV z (j + 1)).trans (hsub z j),
    fun z j => hρ z (j + 1), fun z j => (hS z (j + 1)).trans (hsub z j), fun z j => hmeas z (j + 1),
    fun z j g g' hg hg' he => hloc z (j + 1) g g' hg hg' he⟩

/-- **Relaxed working sets of separated levels are disjoint** when the point is `ρ/32`-close to both centres: if
`|x − cᵢ| ≤ ρᵢ/32` and `64ρ₁ ≤ ρ₂`, the sets `ρᵢ/4 < |·−cᵢ| < 4ρᵢ` do not meet, and `x` lies in both relaxed
holes. -/
theorem o1pers4_relaxed_disjoint (m : ℕ → RationalCube p.d) {i k : ℕ} {x : Space p.d}
    (hi : cubicalRadius (x - HigherDimLFPP.ratPt (m i).1) ≤ ((m i).2.1 : ℝ) / 32)
    (hk : cubicalRadius (x - HigherDimLFPP.ratPt (m k).1) ≤ ((m k).2.1 : ℝ) / 32)
    (hik : 64 * ((m i).2.1 : ℝ) ≤ ((m k).2.1 : ℝ)) :
    Disjoint (o1pers3Work m i) (o1pers3Work m k) ∧ x ∈ (o1pers3In m i).openSet ∧ x ∈ (o1pers3In m k).openSet := by
  have hρi := o1pers3_rad_pos m i
  have hρk := o1pers3_rad_pos m k
  refine ⟨Set.disjoint_left.2 fun v hv hv' => ?_, (o1pers3_mem_In_iff m i x).2 (by linarith),
    (o1pers3_mem_In_iff m k x).2 (by linarith)⟩
  have t1 := cubicalRadius_sub_le v x (HigherDimLFPP.ratPt (m k).1)
  have t2 := cubicalRadius_sub_le v (HigherDimLFPP.ratPt (m i).1) x
  have t3 : cubicalRadius (HigherDimLFPP.ratPt (m i).1 - x) = cubicalRadius (x - HigherDimLFPP.ratPt (m i).1) :=
    cubicalRadius_sub_comm _ _
  have h1 := hv.2
  have h2 := hv'.1
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.o1pers4_closed
#print axioms PositiveQMetric.o1n47cReg_holds
#print axioms PositiveQMetric.o1n47cReg_holds_dens
#print axioms PositiveQMetric.o1pers4_locality_shift
#print axioms PositiveQMetric.o1pers4_relaxed_disjoint
