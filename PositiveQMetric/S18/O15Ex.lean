import PositiveQMetric.S18.T18F4Obligations
import PositiveQMetric.S21.ShellQuantileCanonicalQ
import PositiveQMetric.S18.T18PDc3cRatio

/-!
# O15-Ex: field 4's obligation O15 and the common event's bound `hEx`

* **`o15ex_o15 : T18F4O15 p`** — obligation O15 exactly as typed in `S18/T18F4Obligations.lean`
  (f9383e2bc): the macro member `t18ExMac` of the record's common event has probability
  `≤ pUp/192` at every radius, for a constant `ℓ > 0` chosen before the radius. It is
  `s21_macroShell_canonical` (D3a's `hmac`, from `0 < Q p` alone) read in `.real` form; the
  hypotheses `Canonical p D`, `PreStrong p D` of O15 are not used.
* `o15ex_macro_of_upper`: the same member for the competitor `D` of a canonical `E` whose profile is
  `c`, through an upper comparison `UpperConst (i11Law p) (i11Metric D) (i11Metric E) C`
  (`s21_macroShell_canonical_of_upper`) — in case the record's `c` is the profile of the other rule.
* **The whole common event** `t18ExR5 = macro ∪ shell ∪ chain (density form) ∪ lower unit range`:
  `o15ex_hEx` assembles the record's `hEx` bound `pUp/48` from O10 (`t18pdc3a_shellDensityL_R`,
  both depths at `N`, `nᵢ = ⌈θN⌉ − k₀`), the lower unit range (`t18pdc3c_hlo_event_real_of_pos`),
  the macro member and the chain member's bound `O15ExChainBound` (O9's conclusion at one
  `(εc, AHc, Nc)`). The shell radius is `r₀ := r₁ * R` (O10's radius), not a constant:
  `t18ExR5_hEx` (f9383e2bc) asks the shell bound at one fixed `r₀` for every `R`, which O10 does not
  give.
* `o15ex_hEx_self`, `o15ex_hEx_of_o9`: the same with `c` a profile of `D` and the macro member from
  O15; and with the chain member from O9 (`T18F4O9`).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

/-! ## O15 as typed -/

/-- **O15 (as typed in `T18F4Obligations`)**: `s21_macroShell_canonical` in `.real` form. -/
theorem o15ex_o15 (p : Parameters) : T18F4O15 p := by
  intro hQ D _hD _hDpre c hc pUp hpUp
  obtain ⟨ℓ, hℓ, h⟩ := s21_macroShell_canonical p hQ hc (pUp / 192) (by positivity)
  refine ⟨ℓ, hℓ, fun R hR => ?_⟩
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h R hR)

/-- The macro member at every failure level `q` (O15 with `pUp := 192 q`), for `c` a profile of
`D`. -/
theorem o15ex_macro_self (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) :
    ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ R : ℝ, 0 < R →
      (i11Law p).real (t18ExMac p D c ℓ R) ≤ q := by
  intro q hq
  obtain ⟨ℓ, hℓ, h⟩ := o15ex_o15 p hQ hD hDpre c hc (192 * q) (by positivity)
  exact ⟨ℓ, hℓ, fun R hR => (h R hR).trans_eq (by ring)⟩

/-- **The macro member for the competitor** `D` of a canonical `E` with profile `c`, through the
upper comparison `E ≤ C D` (`s21_macroShell_canonical_of_upper`). -/
theorem o15ex_macro_of_upper (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {C : ℝ} (hC : 0 < C)
    (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C) :
    ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ R : ℝ, 0 < R →
      (i11Law p).real (t18ExMac p D c ℓ R) ≤ q := by
  intro q hq
  obtain ⟨ℓ, hℓ, h⟩ := s21_macroShell_canonical_of_upper p hQ hc hC hup q hq
  refine ⟨ℓ, hℓ, fun R hR => ?_⟩
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hq.le (h R hR)

/-! ## The shell member from O10 -/

/-- **The shell member from O10** (both depths `N₁ = N₂ = N`, `n₁ = n₂ = ⌈θN⌉ − k₀`, radius
`r₀ = r₁ R`): `t18ExShellL` lies in O10's failure event. -/
theorem o15ex_shell_subset (p : Parameters) (D : Rule p) (C b r₁ lam θ : ℝ) (k₀ N : ℕ) (R : ℝ) :
    t18ExShellL p D C b (r₁ * R) lam (⌈θ * N⌉₊ - k₀) (⌈θ * N⌉₊ - k₀) N N R ⊆
      {h | ¬ ∀ w, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
          ⌈θ * N⌉₊ - k₀ ≤ ((Finset.range N).filter
            (fun k => t18sdShellGood (i11Metric D h) (cappedConstraint 0 R) C b (r₁ * R) lam w
              k)).card} := by
  intro h hh hgood
  exact hh fun w hw1 hw2 => ⟨hgood w hw1 hw2, hgood w hw1 hw2⟩

/-! ## The chain member (O9's conclusion at one set of constants) -/

/-- **The chain member's bound at `(εc, AHc, Nc)`** (O9's conclusion, `T18F4O9`, at one envelope
constant and one window depth): for every `pUp > 0`, for small `ε`, at every radius,
`P(t18ExChainD p D c εc AHc Nc ε R) ≤ pUp/192`. -/
def O15ExChainBound (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc AHc : ℝ) (Nc : ℕ) : Prop :=
  ∀ pUp : ℝ, 0 < pUp → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
    (i11Law p).real (t18ExChainD p D c εc AHc Nc ε R) ≤ pUp / 192

/-- O9 (`T18F4O9`) gives `O15ExChainBound` at its envelope constant, for every window depth. -/
theorem o15ex_chainBound_of_o9 (p : Parameters) (h9 : T18F4O9 p) (hQ : 0 < Q p)
    (hpre : S15.T13ACMPrelimitAnnulusMoments p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) {εc : ℝ} (hεc : 0 < εc) :
    ∃ AHc : ℝ, ∀ Nc : ℕ, O15ExChainBound p D c εc AHc Nc := by
  obtain ⟨AHc, H⟩ := h9 hQ hpre hD hDpre c hc εc hεc
  exact ⟨AHc, fun Nc pUp hpUp => H Nc pUp hpUp⟩

/-! ## The whole common event -/

/-- **`hEx` for the record's common event** `Ex ε R := t18ExR5 p D c ℓ C b (r₁ R) λ n n N N εc AHc Nc
(t18pdc3cB0 p) ε R` (macro, local-buffer shells at O10's radius, chain in density form, lower unit
range). Inputs: `D` canonical and `PreStrong` (O10), `c` a profile of a canonical `E` (D3c-hlo),
the macro member at every level (`o15ex_macro_self` or `o15ex_macro_of_upper`) and the chain
member's bound (`O15ExChainBound`). O10's constants come first; for each `pUp`, `ℓ` and `N₀`; then
for every `N ≥ N₀` and every chain constant with its bound, `ε₀`. -/
theorem o15ex_hEx (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) {c : ℝ → ℝ} (hprof : I11RescalingProfile p E c)
    (hMac : ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ R : ℝ, 0 < R →
      (i11Law p).real (t18ExMac p D c ℓ R) ≤ q) :
    ∃ C b r₁ lam θ : ℝ, ∃ k₀ : ℕ, 0 < C ∧ 1 < b ∧ 0 < r₁ ∧ b * r₁ ≤ 1 / 16 ∧ 1 ≤ lam ∧ 0 < θ ∧
      ∀ pUp : ℝ, 0 < pUp → ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ∀ (εc AHc : ℝ) (Nc : ℕ), O15ExChainBound p D c εc AHc Nc →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
          (i11Law p).real (t18ExR5 p D c ℓ C b (r₁ * R) lam (⌈θ * N⌉₊ - k₀) (⌈θ * N⌉₊ - k₀) N N
            εc AHc Nc (t18pdc3cB0 p) ε R) ≤ pUp / 48 := by
  have := s19_normLGFLaw_prob p
  obtain ⟨C, b, r₁, lam, θ, k₀, hC, hb, hr₁, hbr₁, hlam, hθ, h10⟩ := t18pdc3a_shellDensityL_R p hQ
  refine ⟨C, b, r₁, lam, θ, k₀, hC, hb, hr₁, hbr₁, hlam, hθ, fun pUp hpUp => ?_⟩
  have hq : 0 < pUp / 192 := by positivity
  obtain ⟨ℓ, hℓ, hM⟩ := hMac (pUp / 192) hq
  obtain ⟨N₀, hN₀⟩ := h10 (pUp / 192) hq
  refine ⟨ℓ, hℓ, N₀, fun N hN εc AHc Nc hch => ?_⟩
  obtain ⟨ε₁, hε₁, Hch⟩ := hch pUp hpUp
  obtain ⟨ε₂, hε₂, Hlo⟩ := t18pdc3c_hlo_event_real_of_pos p hQ hE hprof (pUp / 192) hq
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε R hR => ?_⟩
  have hε1 : ε ∈ Ioo 0 ε₁ := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hShell : (i11Law p).real (t18ExShellL p D C b (r₁ * R) lam (⌈θ * N⌉₊ - k₀)
      (⌈θ * N⌉₊ - k₀) N N R) ≤ pUp / 192 :=
    (measureReal_mono (o15ex_shell_subset p D C b r₁ lam θ k₀ N R)).trans
      (hN₀ N hN D hD hDpre R hR)
  exact t18ExR5_real_le p D c ℓ C b (r₁ * R) lam _ _ N N εc AHc Nc _ ε R pUp (hM R hR) hShell
    (Hch ε hε1 R hR) (Hlo ε hε.1 (hε.2.trans_le (min_le_right _ _)) R hR)

/-- **`hEx` with `c` a profile of `D`** (macro member from O15, `o15ex_o15`). -/
theorem o15ex_hEx_self (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hprof : I11RescalingProfile p D c) :
    ∃ C b r₁ lam θ : ℝ, ∃ k₀ : ℕ, 0 < C ∧ 1 < b ∧ 0 < r₁ ∧ b * r₁ ≤ 1 / 16 ∧ 1 ≤ lam ∧ 0 < θ ∧
      ∀ pUp : ℝ, 0 < pUp → ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ∀ (εc AHc : ℝ) (Nc : ℕ), O15ExChainBound p D c εc AHc Nc →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
          (i11Law p).real (t18ExR5 p D c ℓ C b (r₁ * R) lam (⌈θ * N⌉₊ - k₀) (⌈θ * N⌉₊ - k₀) N N
            εc AHc Nc (t18pdc3cB0 p) ε R) ≤ pUp / 48 :=
  o15ex_hEx p hQ hD hDpre hD hprof (o15ex_macro_self p hQ hD hDpre hprof)

/-- **`hEx` from O9** (`T18F4O9`, the chain member at its envelope constant `AHc` for the given
`εc`, any window depth `Nc`), O10, D3c-hlo and O15, for `c` a profile of `D`. -/
theorem o15ex_hEx_of_o9 (p : Parameters) (h9 : T18F4O9 p) (hQ : 0 < Q p)
    (hpre : S15.T13ACMPrelimitAnnulusMoments p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hprof : I11RescalingProfile p D c) {εc : ℝ}
    (hεc : 0 < εc) :
    ∃ AHc : ℝ, ∃ C b r₁ lam θ : ℝ, ∃ k₀ : ℕ, 0 < C ∧ 1 < b ∧ 0 < r₁ ∧ b * r₁ ≤ 1 / 16 ∧
      1 ≤ lam ∧ 0 < θ ∧
      ∀ pUp : ℝ, 0 < pUp → ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Nc : ℕ,
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
          (i11Law p).real (t18ExR5 p D c ℓ C b (r₁ * R) lam (⌈θ * N⌉₊ - k₀) (⌈θ * N⌉₊ - k₀) N N
            εc AHc Nc (t18pdc3cB0 p) ε R) ≤ pUp / 48 := by
  obtain ⟨AHc, hch⟩ := o15ex_chainBound_of_o9 p h9 hQ hpre hD hDpre hprof hεc
  obtain ⟨C, b, r₁, lam, θ, k₀, hC, hb, hr₁, hbr₁, hlam, hθ, H⟩ :=
    o15ex_hEx_self p hQ hD hDpre hprof
  refine ⟨AHc, C, b, r₁, lam, θ, k₀, hC, hb, hr₁, hbr₁, hlam, hθ, fun pUp hpUp => ?_⟩
  obtain ⟨ℓ, hℓ, N₀, HN⟩ := H pUp hpUp
  exact ⟨ℓ, hℓ, N₀, fun N hN Nc => HN N hN εc AHc Nc (hch Nc)⟩

end PositiveQMetric

end

#print axioms PositiveQMetric.o15ex_o15
#print axioms PositiveQMetric.o15ex_macro_self
#print axioms PositiveQMetric.o15ex_macro_of_upper
#print axioms PositiveQMetric.o15ex_shell_subset
#print axioms PositiveQMetric.o15ex_chainBound_of_o9
#print axioms PositiveQMetric.o15ex_hEx
#print axioms PositiveQMetric.o15ex_hEx_self
#print axioms PositiveQMetric.o15ex_hEx_of_o9
