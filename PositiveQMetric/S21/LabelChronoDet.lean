import PositiveQMetric.S21.B_EventShell
import PositiveQMetric.S20.ContractBasics
import PositiveQMetric.S20.B_22
import PositiveQMetric.S19.Collector
import PositiveQMetric.S19.Iteration

/-!
# T4-Chrono, deterministic part: the weight-one chronological contract from the thin-shell contract

Task T4-Chrono (QAUDIT-9 §G2.3, clause (c) of `T21R5LabelCert`). At one outcome, the label's
chronological contract **with weight `1`** (`S20.ChronologicalContract E D (fun _ => 1) f U W c β ε`)
follows from

* the label's thin-shell contract (clause (b), R3c's `S21BShellContract`: Lemma 13.36's least all-arm
  excesses with a unit of slack, discounted series `≤ Hr`, `qR = εA/(c+εA)`), with the shells outside
  the profile's support and inside the path buffer `U`, and
* one lower crossing bound of the competitor `D` between the support's outer radius `ρ` and the first
  shell radius `R 0` (the own-region charge),

with active ratio `c` (the shell contract's), threshold `β < min(a, s)` and inactive budget
`ε = (εA((c+εA)/c + Hr/εA) + Hr + 1)·s`.

The argument is the pathwise Lemma 13.37 (paper 4657–4682) run on an arbitrary admissible pair
`(P, μ)` instead of a hybrid curve: the nested first-to-last collector intervals
(`s19_exists_nested_collector_shells`), the untouched shell arms (their `D`-length is dominated by
`μ` because the closed shells lie in `U`, `s20_len_le_of_admissible`; they are `D`-curves by
`s20_isCurve_of_admissible`), Lemma 13.36's connectors (`s21B_connectors_of_shellContract`), and the
scalar span cap (`s19_collector_span_of_no_shortcut`) applied from the first shell on. A connector
of ratio `< c` on an interval of mass `> β` is an active interval; its own-region charge is the
`D`-crossing from the first shell down to the support (`s20_down_crossing`), which lies in `U`.
Otherwise the span cap bounds the mass of the first collector, and the shell-0 connector is an
inactive restoration of bounded cost bracketing every support visit.

**Consequence for the design (report T4-Chrono).** Clause (c) *as typed* (weight `1`, free `ε₀`)
carries no information beyond clause (b) and a crossing quantile; it is not Proposition 13.42's
content (a *prescribed small* inactive budget `ε₀ < C·g/16`, obtained only with the constructed
discount profile). See the report.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open S19

variable {d : ℕ}

/-- The cubical distance is the cubical radius of the difference. -/
theorem t21lc_linfDist_eq (z y : Space d) : linfDist z y = cubicalRadius (y - z) := rfl

/-- The weight-one contract is monotone in the inactive budget. -/
theorem t21lc_contract_mono_eps {X : Type*} [TopologicalSpace X] {E D : ExtMetric X}
    {w f : X → ℝ} {U W : Set X} {c b ε ε' : ℝ} (hεε' : ε ≤ ε')
    (h : S20.ChronologicalContract E D w f U W c b ε) :
    S20.ChronologicalContract E D w f U W c b ε' := by
  intro P μ hc hμ h0 h1 hvis
  rcases h P μ hc hμ h0 h1 hvis with hA | hI
  · exact Or.inl hA
  · right
    obtain ⟨a, t, ha, hat, ht, haW, htW, hbr, hcost⟩ := hI
    exact ⟨a, t, ha, hat, ht, haW, htW, hbr, hcost.trans_le (ENNReal.ofReal_le_ofReal hεε')⟩

/-- The shell contract is monotone in its bound `Hr`. -/
theorem t21lc_shellContract_mono {D E : ExtMetric (Space d)} {z : Space d} {R : ℕ → ℝ}
    {ε s qR Hr Hr' : ℝ} (hH : Hr ≤ Hr') (h : S21BShellContract D E z R ε s qR Hr) :
    S21BShellContract D E z R ε s qR Hr' :=
  h.trans (ENNReal.ofReal_le_ofReal hH)

/-- An `E`-curve inside `W` bounds the internal distance of any two points equal to its ends. -/
theorem t21lc_internal_le_len {X : Type*} (E : ExtMetric X) (W : Set X) {γ : ℝ → X} {c₀ c₁ : ℝ}
    (hγ : E.IsCurve γ c₀ c₁) (hW : MapsTo γ (Icc c₀ c₁) W) {x y : X} (hx : x ∈ W) (hy : y ∈ W)
    (hx' : γ c₀ = x) (hy' : γ c₁ = y) :
    E.internal W (⟨x, hx⟩, ⟨y, hy⟩) ≤ E.len γ c₀ c₁ := by
  subst hx' hy'
  exact E.internal_le_len W hγ hW

/-- The real form of the shell contract: with `H k = (excess_k + 1).toReal`, the discounted series
is summable and at most `Hr`. -/
theorem t21lc_shell_real {D E : ExtMetric (Space d)} {z : Space d} {R : ℕ → ℝ} {ε s qR Hr : ℝ}
    (hqR : 0 < qR) (h : S21BShellContract D E z R ε s qR Hr) :
    Summable (fun k => qR ^ k * (s21BShellExcess D E z R ε s k + 1).toReal) ∧
      ∑' k, qR ^ k * (s21BShellExcess D E z R ε s k + 1).toReal ≤ Hr := by
  set H : ℕ → ℝ := fun k => (s21BShellExcess D E z R ε s k + 1).toReal with hHdef
  have hfin : ∀ k, s21BShellExcess D E z R ε s k + 1 ≠ ⊤ :=
    s21B_shellExcess_add_one_ne_top hqR h
  have hterm : ∀ k, ENNReal.ofReal (qR ^ k) * (s21BShellExcess D E z R ε s k + 1) =
      ENNReal.ofReal (qR ^ k * H k) := by
    intro k
    rw [ENNReal.ofReal_mul (pow_nonneg hqR.le k), hHdef, ENNReal.ofReal_toReal (hfin k)]
  have h' : ∑' k, ENNReal.ofReal (qR ^ k * H k) ≤ ENNReal.ofReal Hr := by
    have h0 : ∑' k, ENNReal.ofReal (qR ^ k) * (s21BShellExcess D E z R ε s k + 1) ≤
        ENNReal.ofReal Hr := h
    simpa only [hterm] using h0
  have hne : ∑' k, ENNReal.ofReal (qR ^ k * H k) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h'
  have hnn : ∀ k, 0 ≤ qR ^ k * H k := fun k => mul_nonneg (pow_nonneg hqR.le k) ENNReal.toReal_nonneg
  have hsum : Summable (fun k => qR ^ k * H k) := by
    have := ENNReal.summable_toReal hne
    simpa only [ENNReal.toReal_ofReal (hnn _)] using this
  refine ⟨hsum, ?_⟩
  have heq := ENNReal.ofReal_tsum_of_nonneg hnn hsum
  rw [← heq] at h'
  have hHr1 : (1 : ℝ) ≤ Hr := by
    by_contra hlt
    exact s21B_not_shellContract_of_lt_one (not_le.mp hlt) h
  rcases ENNReal.ofReal_le_ofReal_iff'.mp h' with h1 | h1
  · exact h1
  · linarith

/-- **T4-Chrono, deterministic core.** At one outcome: the thin-shell contract of the label (shells
`R k ↑ < Rinf`, outside the support `{linfDist z · ≤ ρ}`; every closed shell and the crossing
annulus `{ρ ≤ linfDist z · ≤ R 0}` inside the path buffer `U ⊆ W`; the complement of `W` beyond
`Rinf`, i.e. `x ∉ W → Rinf < linfDist z x`) and the `D`-crossing bound `a` from the support's outer
sphere to the first shell give the weight-one chronological contract with active ratio `c`,
threshold `β` (`0 < β < a`, `β < s`) and inactive budget `(εA((c+εA)/c + Hr/εA) + Hr + 1)·s`. -/
theorem t21lc_contract_of_shell {E D : ExtMetric (Space d)} {z : Space d}
    {U W : Set (Space d)} {f : Space d → ℝ} {R : ℕ → ℝ} {Rinf ρ s c εA Hr a β : ℝ}
    (hR : StrictMono R) (hRinf : ∀ k, R k < Rinf)
    (hWout : ∀ x, x ∉ W → Rinf < linfDist z x)
    (hUshell : ∀ x, ρ ≤ linfDist z x → linfDist z x < Rinf → x ∈ U)
    (hUW : U ⊆ W)
    (hsupp : ∀ x, 0 < f x → linfDist z x ≤ ρ) (hρR : ρ < R 0)
    (hs : 0 < s) (hc : 0 < c) (hεA : 0 < εA)
    (hshell : S21BShellContract D E z R εA s (εA / (c + εA)) Hr)
    (hcross : ∀ x y, linfDist z x ≤ ρ → R 0 ≤ linfDist z y → ENNReal.ofReal a ≤ D (x, y))
    (hβ : 0 < β) (hβa : β < a) (hβs : β < s) :
    S20.ChronologicalContract E D (fun _ => 1) f U W c β
      ((εA * ((c + εA) / c + Hr / εA) + Hr + 1) * s) := by
  classical
  intro P μ hPc hadm h0 h1 hvis
  have hfinμ : IsFiniteMeasure μ := hadm.1
  have hnullμ : NullSingletonClass μ := hadm.2.1
  set q : ℝ := εA / (c + εA) with hqdef
  have hcε : 0 < c + εA := add_pos hc hεA
  have hq : 0 < q := div_pos hεA hcε
  have hq1 : q < 1 := (div_lt_one hcε).mpr (by linarith)
  have hHr1 : 1 ≤ Hr := by
    by_contra hlt
    exact s21B_not_shellContract_of_lt_one (not_le.mp hlt) hshell
  -- the radial profile of the path
  set F : ℝ → ℝ := fun t => linfDist z (P t) with hFdef
  have hFc : ContinuousOn F (Icc 0 1) :=
    (HigherDimLQGMetric.DGZ.continuous_linfDist z).comp_continuousOn hPc
  have hF0 : Rinf < F 0 := hWout _ h0
  have hF1 : Rinf < F 1 := hWout _ h1
  obtain ⟨s₀, hs₀, hfs₀⟩ := hvis
  have hFs₀ : F s₀ ≤ ρ := hsupp _ hfs₀
  have hvisit : ∃ t ∈ Icc (0 : ℝ) 1, F t ≤ R 0 := ⟨s₀, hs₀, hFs₀.trans hρR.le⟩
  obtain ⟨a', b', u, v, hmain, hnest, hmass, hmassT, hbr⟩ :=
    s19_exists_nested_collector_shells μ R zero_le_one hFc hR hRinf hF0 hF1 hvisit
  have hRj0 : ∀ j, R 0 ≤ R j := fun j => hR.monotone (Nat.zero_le j)
  -- closed shells lie in `U`
  have hshellU : ∀ j x, R j ≤ linfDist z x → linfDist z x ≤ R (j + 1) → x ∈ U := fun j x h₁ h₂ =>
    hUshell x (hρR.le.trans ((hRj0 j).trans h₁)) (h₂.trans_lt (hRinf _))
  -- the two untouched arms of each shell
  have hinB : ∀ j, ∀ t ∈ Icc (u j) (a' j), R j ≤ F t ∧ F t ≤ R (j + 1) := by
    intro j
    obtain ⟨-, -, -, -, -, hFa, -, hFu, -, hin, -, -⟩ := hmain j
    have hRR := (hR (Nat.lt_succ_self j)).le
    exact b2_Icc_bounds ⟨by rw [hFu]; exact hRR, le_of_eq hFu⟩
      ⟨le_of_eq hFa.symm, by rw [hFa]; exact hRR⟩ hin
  have houtB : ∀ j, ∀ t ∈ Icc (b' j) (v j), R j ≤ F t ∧ F t ≤ R (j + 1) := by
    intro j
    obtain ⟨-, -, -, -, -, -, hFb, -, hFv, -, hout, -⟩ := hmain j
    have hRR := (hR (Nat.lt_succ_self j)).le
    exact b2_Icc_bounds ⟨le_of_eq hFb.symm, by rw [hFb]; exact hRR⟩
      ⟨by rw [hFv]; exact hRR, le_of_eq hFv⟩ hout
  have hinU : ∀ j, MapsTo P (Icc (u j) (a' j)) U := fun j t ht =>
    hshellU j (P t) (hinB j t ht).1 (hinB j t ht).2
  have houtU : ∀ j, MapsTo P (Icc (b' j) (v j)) U := fun j t ht =>
    hshellU j (P t) (houtB j t ht).1 (houtB j t ht).2
  have hu0 : ∀ j, 0 ≤ u j := fun j => (hmain j).1
  have hua : ∀ j, u j < a' j := fun j => (hmain j).2.1
  have hab : ∀ j, a' j ≤ b' j := fun j => (hmain j).2.2.1
  have hbv : ∀ j, b' j < v j := fun j => (hmain j).2.2.2.1
  have hv1 : ∀ j, v j ≤ 1 := fun j => (hmain j).2.2.2.2.1
  have ha1 : ∀ j, a' j ≤ 1 := fun j => (hab j).trans ((hbv j).le.trans (hv1 j))
  have hb0 : ∀ j, 0 ≤ b' j := fun j => (hu0 j).trans ((hua j).le.trans (hab j))
  have hinCurve : ∀ j, D.IsCurve P (u j) (a' j) := fun j =>
    s20_isCurve_of_admissible D hadm one_pos (hu0 j) (hua j).le (ha1 j) (hinU j) (fun _ _ => le_rfl)
  have houtCurve : ∀ j, D.IsCurve P (b' j) (v j) := fun j =>
    s20_isCurve_of_admissible D hadm one_pos (hb0 j) (hbv j).le (hv1 j) (houtU j) (fun _ _ => le_rfl)
  have hinLen : ∀ j, D.len P (u j) (a' j) ≤ μ (Icc (u j) (a' j)) := fun j => by
    have := s20_len_le_of_admissible D hadm (m := 1) (hu0 j) (hua j).le (ha1 j) (hinU j)
      (fun _ _ => le_rfl)
    simpa using this
  have houtLen : ∀ j, D.len P (b' j) (v j) ≤ μ (Icc (b' j) (v j)) := fun j => by
    have := s20_len_le_of_admissible D hadm (m := 1) (hb0 j) (hbv j).le (hv1 j) (houtU j)
      (fun _ _ => le_rfl)
    simpa using this
  have hinFin : ∀ j, D.len P (u j) (a' j) < ⊤ := fun j => (hinLen j).trans_lt (measure_lt_top _ _)
  have houtFin : ∀ j, D.len P (b' j) (v j) < ⊤ := fun j => (houtLen j).trans_lt (measure_lt_top _ _)
  have hinArm : ∀ j, b2ShellArm z R j P (u j) (a' j) := fun j =>
    ⟨hua j, hPc.mono (Icc_subset_Icc (hu0 j) (ha1 j)), hinB j,
      Or.inl ⟨(hmain j).2.2.2.2.2.2.2.1, (hmain j).2.2.2.2.2.1⟩⟩
  have houtArm : ∀ j, b2ShellArm z R j P (b' j) (v j) := fun j =>
    ⟨hbv j, hPc.mono (Icc_subset_Icc (hb0 j) (hv1 j)), houtB j,
      Or.inr ⟨(hmain j).2.2.2.2.2.2.1, (hmain j).2.2.2.2.2.2.2.2.1⟩⟩
  -- Lemma 13.36's connectors at this outcome
  have hconn := s21B_connectors_of_shellContract hs hq hshell
  have hcj := fun j => hconn j P P (u j) (a' j) (b' j) (v j) (hinArm j) (houtArm j) (hinCurve j)
    (houtCurve j) (hinFin j) (houtFin j)
  choose tm htm tp htp γ c₀ c₁ hγ hγ0 hγ1 hγS hγlen using hcj
  -- the shells lie in `W`
  have hShW : ∀ j, b2Shell z R j ⊆ W := fun j x hx =>
    hUW (hshellU j x hx.1.le hx.2.le)
  have hγW : ∀ j, MapsTo (γ j) (Icc (c₀ j) (c₁ j)) W := fun j => (hγS j).mono_right (hShW j)
  have htmW : ∀ j, P (tm j) ∈ W := fun j =>
    hUW (hinU j (htm j))
  have htpW : ∀ j, P (tp j) ∈ W := fun j =>
    hUW (houtU j (htp j))
  -- real sequences
  set Hk : ℕ → ℝ := fun k => (s21BShellExcess D E z R εA s k + 1).toReal with hHkdef
  obtain ⟨hsumm, htsum⟩ := t21lc_shell_real hq hshell
  have hHkfin : ∀ k, s21BShellExcess D E z R εA s k + 1 ≠ ⊤ :=
    s21B_shellExcess_add_one_ne_top hq hshell
  have hHk0 : ∀ k, 0 ≤ Hk k := fun k => ENNReal.toReal_nonneg
  set T : ℕ → ℝ := fun j => (μ (Icc (a' j) (b' j))).toReal with hTdef
  set J : ℕ → ℝ := fun j => (μ (Icc (tm j) (tp j))).toReal with hJdef
  set arm : ℕ → ℝ := fun j => (D.len P (u j) (a' j) + D.len P (b' j) (v j)).toReal with harmdef
  set cost : ℕ → ℝ := fun j => (E.len (γ j) (c₀ j) (c₁ j)).toReal with hcostdef
  set L : ℝ := (μ (Icc (0 : ℝ) 1)).toReal with hLdef
  have harmfin : ∀ j, D.len P (u j) (a' j) + D.len P (b' j) (v j) ≠ ⊤ := fun j =>
    ENNReal.add_ne_top.mpr ⟨(hinFin j).ne, (houtFin j).ne⟩
  have hcostfin : ∀ j, E.len (γ j) (c₀ j) (c₁ j) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (harmfin j), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hHkfin j)⟩) (hγlen j)
  have hT0 : ∀ j, 0 ≤ T j := fun j => ENNReal.toReal_nonneg
  have hTL : ∀ j, T j ≤ L := fun j =>
    ENNReal.toReal_mono (measure_ne_top _ _) (hmassT j)
  have hTJ : ∀ j, T j ≤ J j := fun j =>
    ENNReal.toReal_mono (measure_ne_top _ _) (hbr j (tm j) (tp j) (htm j) (htp j)).1
  have harmE : ∀ j, D.len P (u j) (a' j) + D.len P (b' j) (v j) + μ (Icc (a' j) (b' j)) ≤
      μ (Icc (a' (j + 1)) (b' (j + 1))) := fun j =>
    le_trans (add_le_add (add_le_add (hinLen j) (houtLen j)) le_rfl) (hmass j)
  have harm : ∀ j, arm j ≤ T (j + 1) - T j := by
    intro j
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (harmE j)
    rw [ENNReal.toReal_add (harmfin j) (measure_ne_top _ _)] at h
    change arm j + T j ≤ T (j + 1) at h
    linarith
  have hcost : ∀ j, cost j ≤ εA * arm j + s * Hk j := by
    intro j
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (harmfin j), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hHkfin j)⟩) (hγlen j)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (harmfin j))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hHkfin j)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hεA.le, ENNReal.toReal_ofReal hs.le] at h
    exact h
  -- nesting of the collector intervals
  have hnest0 : ∀ j, Icc (a' 0) (b' 0) ⊆ Icc (a' j) (b' j) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hnest n)
  have ha0j : ∀ j, a' j ≤ a' 0 := fun j =>
    (hnest0 j ⟨le_rfl, hab 0⟩).1
  have hb0j : ∀ j, b' 0 ≤ b' j := fun j =>
    (hnest0 j ⟨hab 0, le_rfl⟩).2
  -- the support visit lies in the first collector interval
  have hs₀ab : s₀ ∈ Icc (a' 0) (b' 0) :=
    (hmain 0).2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀ (hFs₀.trans hρR.le)
  -- the own-region charge: the `D`-crossing from the first shell down to the support
  obtain ⟨α, β', hα, hαβ, hβ's, hFα, hFβ', hbetween⟩ :=
    s20_down_crossing (g := F) hs₀ab.1 (hFc.mono (Icc_subset_Icc
      ((hu0 0).trans (hua 0).le) hs₀.2)) hρR (le_of_eq (hmain 0).2.2.2.2.2.1.symm) hFs₀
  have hchU : MapsTo P (Icc α β') U := fun t ht =>
    hUshell (P t) (hbetween t ht).1 ((hbetween t ht).2.trans_lt (hRinf 0))
  have hcharge : ENNReal.ofReal β < μ (Icc α β') := by
    have hα0 : 0 ≤ α := ((hu0 0).trans (hua 0).le).trans hα
    have hβ'1 : β' ≤ 1 := hβ's.trans hs₀.2
    have hlen := s20_len_le_of_admissible D hadm (m := 1) hα0 hαβ.le hβ'1 hchU
      (fun _ _ => le_rfl)
    rw [ENNReal.ofReal_one, one_mul] at hlen
    have hD : ENNReal.ofReal a ≤ D (P α, P β') := by
      rw [D.comm]
      exact hcross (P β') (P α) hFβ'.le (le_of_eq hFα.symm)
    calc ENNReal.ofReal β < ENNReal.ofReal a := (ENNReal.ofReal_lt_ofReal_iff (hβ.trans hβa)).mpr hβa
      _ ≤ D (P α, P β') := hD
      _ ≤ D.len P α β' := D.le_len P hαβ.le
      _ ≤ μ (Icc α β') := hlen
  -- a connector of ratio `< c` on an interval of mass `> β` is active
  have hact_of : ∀ j, β < J j → cost j < c * J j →
      S20.ActiveWithOwnCharge E (fun _ => 1) W c β P μ := by
    intro j hJβ hlt
    have htmtp : tm j < tp j := by
      rcases lt_or_ge (tm j) (tp j) with h | h
      · exact h
      · exfalso
        have heq : tm j = tp j := le_antisymm
          ((htm j).2.trans ((hab j).trans (htp j).1)) h
        have : J j = 0 := by
          simp only [hJdef, heq, Icc_self, measure_singleton, ENNReal.toReal_zero]
        linarith
    refine ⟨tm j, tp j, (hu0 j).trans (htm j).1, htmtp, (htp j).2.trans (hv1 j), htmW j, htpW j,
      ?_, ?_, α, β', ?_, hαβ.le, ?_, fun t ht => hUW (hchU ht), hcharge⟩
    · rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Icc (tm j) (tp j)))]
      exact (ENNReal.ofReal_lt_ofReal_iff (hβ.trans hJβ)).mpr hJβ
    · rw [← S20.internal_eq_weightedDistOn_one E W (htmW j) (htpW j)]
      calc E.internal W (⟨P (tm j), htmW j⟩, ⟨P (tp j), htpW j⟩) ≤ E.len (γ j) (c₀ j) (c₁ j) :=
            t21lc_internal_le_len E W (hγ j) (hγW j) (htmW j) (htpW j) (hγ0 j) (hγ1 j)
        _ = ENNReal.ofReal (cost j) := (ENNReal.ofReal_toReal (hcostfin j)).symm
        _ < ENNReal.ofReal (c * J j) :=
            (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hlt)).mpr hlt
        _ = ENNReal.ofReal c * μ (Icc (tm j) (tp j)) := by
            rw [ENNReal.ofReal_mul hc.le, hJdef, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · exact (htm j).2.trans ((ha0j j).trans hα)
    · exact hβ's.trans (hs₀ab.2.trans ((hb0j j).trans (htp j).1))
  -- main dichotomy
  by_cases hA : S20.ActiveWithOwnCharge E (fun _ => 1) W c β P μ
  · exact Or.inl hA
  right
  set bS : ℝ := (β / s + 1) / 2 with hbSdef
  have hβs' : β / s < 1 := (div_lt_one hs).mpr hβs
  have hbS0 : 0 < bS := by
    have : 0 < β / s := div_pos hβ hs
    rw [hbSdef]; linarith
  have hbS1 : bS ≤ 1 := by rw [hbSdef]; linarith
  have hbSβ : β < bS * s := by
    rw [hbSdef]
    have : (β / s + 1) / 2 * s = (β + s) / 2 := by field_simp
    rw [this]; linarith
  have hno : ∀ j, bS * s ≤ J j → c * J j ≤ cost j := by
    intro j hj
    by_contra hlt
    exact hA (hact_of j (hbSβ.trans_le hj) (not_le.mp hlt))
  -- the span cap from the first shell on
  have hsumm1 : Summable (fun j => q ^ j * Hk (j + 1)) := by
    have h1 := (summable_nat_add_iff 1).mpr hsumm
    have : (fun j => q ^ j * Hk (j + 1)) = fun j => q⁻¹ * (q ^ (j + 1) * Hk (j + 1)) := by
      funext j
      rw [pow_succ]; field_simp
    rw [this]
    exact h1.mul_left q⁻¹
  have hspan := s19_collector_span_of_no_shortcut hc hεA hs.le hbS0 hbS1
    (fun j => T (j + 1)) (fun j => J (j + 1)) (fun j => arm (j + 1)) (fun j => cost (j + 1))
    (fun j => Hk (j + 1)) (fun j => hT0 _) (fun j => hTL _) (fun j => hHk0 _) (fun j => hTJ _)
    (fun j => harm _) (fun j => hcost _) (fun j => hno _) hsumm1
  -- bound the shifted series by `Hr / q`
  have htail : ∑' j, q ^ j * Hk (j + 1) ≤ Hr / q := by
    have h1 : ∑' j, q ^ (j + 1) * Hk (j + 1) ≤ Hr := by
      have := hsumm.tsum_eq_zero_add
      have h0 : 0 ≤ q ^ 0 * Hk 0 := mul_nonneg (pow_nonneg hq.le 0) (hHk0 0)
      linarith
    have h2 : ∑' j, q ^ j * Hk (j + 1) = q⁻¹ * ∑' j, q ^ (j + 1) * Hk (j + 1) := by
      rw [← tsum_mul_left]
      congr 1
      funext j
      rw [pow_succ]; field_simp
    rw [h2, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hq.le)
  have hK : (1 / (1 - q) + (∑' j, q ^ j * Hk (j + 1)) / (c + εA)) ≤ (c + εA) / c + Hr / εA := by
    have e0 : 1 - q = c / (c + εA) := by
      rw [hqdef, eq_div_iff hcε.ne', sub_mul, div_mul_cancel₀ _ hcε.ne']
      ring
    have e1 : 1 / (1 - q) = (c + εA) / c := by
      rw [e0, one_div_div]
    have e2 : Hr / q / (c + εA) = Hr / εA := by
      rw [hqdef]
      field_simp
    rw [e1]
    have : (∑' j, q ^ j * Hk (j + 1)) / (c + εA) ≤ Hr / q / (c + εA) :=
      div_le_div_of_nonneg_right htail hcε.le
    rw [e2] at this
    linarith
  have hT1 : T 1 ≤ ((c + εA) / c + Hr / εA) * s := by
    have := hspan
    simp only [zero_add] at this
    exact this.trans (mul_le_mul_of_nonneg_right hK hs.le)
  -- the inactive restoration through the shell-0 connector
  have hHk0Hr : Hk 0 ≤ Hr := by
    have := hsumm.le_tsum 0 (fun j _ => mul_nonneg (pow_nonneg hq.le j) (hHk0 j))
    simp only [pow_zero, one_mul] at this
    exact this.trans htsum
  have hcost0 : cost 0 < (εA * ((c + εA) / c + Hr / εA) + Hr + 1) * s := by
    have harm0 : arm 0 ≤ T 1 := by have := harm 0; have := hT0 0; simp only [zero_add] at *; linarith
    have h1 := hcost 0
    have h2 : εA * arm 0 ≤ εA * (((c + εA) / c + Hr / εA) * s) :=
      mul_le_mul_of_nonneg_left (harm0.trans hT1) hεA.le
    have h3 : s * Hk 0 ≤ s * Hr := mul_le_mul_of_nonneg_left hHk0Hr hs.le
    nlinarith
  have htm0 : tm 0 < tp 0 := by
    have : a' 0 < s₀ := hα.trans_lt (hαβ.trans_le hβ's)
    exact ((htm 0).2.trans_lt this).trans_le (hs₀ab.2.trans (htp 0).1)
  refine ⟨tm 0, tp 0, (hu0 0).trans (htm 0).1, htm0, (htp 0).2.trans (hv1 0), htmW 0, htpW 0,
    ?_, ?_⟩
  · intro t ht hft
    have hab0 := (hmain 0).2.2.2.2.2.2.2.2.2.2.2 t ht ((hsupp _ hft).trans hρR.le)
    exact ⟨(htm 0).2.trans hab0.1, hab0.2.trans (htp 0).1⟩
  · calc E.internal W (⟨P (tm 0), htmW 0⟩, ⟨P (tp 0), htpW 0⟩) ≤ E.len (γ 0) (c₀ 0) (c₁ 0) :=
          t21lc_internal_le_len E W (hγ 0) (hγW 0) (htmW 0) (htpW 0) (hγ0 0) (hγ1 0)
      _ = ENNReal.ofReal (cost 0) := (ENNReal.ofReal_toReal (hcostfin 0)).symm
      _ < ENNReal.ofReal ((εA * ((c + εA) / c + Hr / εA) + Hr + 1) * s) :=
          (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hcost0)).mpr hcost0

end PositiveQMetric

#print axioms PositiveQMetric.t21lc_contract_of_shell
