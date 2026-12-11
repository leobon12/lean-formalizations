import PositiveQMetric.S18.O1CertSSplit3

/-!
# O1-Unif, part 2: the certified set is monotone in `(Λ, κ)`; the countable menu (AUD-SPLIT2 N2)

`O1UniformAt` (`S18/O1CertSSplit3.lean`) asks for deterministic `Λ, κ`. Lemma 13.27 needs a **countable** menu
of working events, and AUD-SPLIT2 N2 says that the margin must be part of the menu index. This file proves that
the certified set `o1slackGood` grows when `Λ` grows and when `κ` shrinks (`o1unif_good_mono`):
* `O1TplBnd K₀ Λ` is monotone in `Λ` (`o1unif_tplBnd_mono`);
* `O1RobustSlack cert ξ t` is antitone in the profile error `t ≥ 0` (`o1unif_slack_mono`). The cutoff clause
  needs a case split on the sign of `C·A`; for `C·A ≤ 0` it follows from the certificate's own `reserve_cutoff`;
* the carrier margin `r·κ` only shrinks.

So the menu `(Λ, κ) = (n+1, 1/(n+1))`, `n : ℕ`, is cofinal (`o1unif_menu_cofinal`) and its bad sets
`o1unifBad … (n+1) (1/(n+1))` decrease in `n` (`o1unif_menuBad_anti`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. Monotonicity of the three clauses -/

/-- `O1TplBnd K₀ Λ` is monotone in `Λ`. -/
theorem o1unif_tplBnd_mono {d : ℕ} {K₀ : T18C7Consts} {Λ Λ' : ℝ} (hΛ : Λ ≤ Λ')
    {τ : T18C7Consts × (T18O1Template d × Set (Space d))} (h : O1TplBnd K₀ Λ τ) :
    O1TplBnd K₀ Λ' τ := by
  obtain ⟨hok, hΛ0, hb, hrG, hlip, hbuf, hband, hW, hf, hdisc, hsep⟩ := h
  have hΛ'0 : 0 < Λ' := lt_of_lt_of_le hΛ0 hΛ
  have hinv : Λ'⁻¹ ≤ Λ⁻¹ := inv_anti₀ hΛ0 hΛ
  refine ⟨hok, hΛ'0, hinv.trans hb, hrG.trans hΛ, fun x y => ?_, fun k hk => hbuf k (hΛ.trans hk),
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun k x hx y hy => ?_⟩
  · exact (hlip x y).trans (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))
  · obtain ⟨h1, h2⟩ := hband x hx
    exact ⟨by linarith, by linarith⟩
  · have := hW x hx
    linarith
  · obtain ⟨h1, h2⟩ := hf x hx
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := hdisc x hx
    exact ⟨by linarith, by linarith⟩
  · exact hinv.trans (hsep k x hx y hy)

/-- **The slack is antitone in the profile error**: slack at `t` gives slack at every `t' ∈ [0, t]`
(weight exponent `ξ ≥ 0`). -/
theorem o1unif_slack_mono {X : Type*} [MetricSpace X] {cert : S17.WallCertificate X} {ξ t t' : ℝ}
    (hξ : 0 ≤ ξ) (ht' : 0 ≤ t') (htt : t' ≤ t) (h : O1RobustSlack cert ξ t) :
    O1RobustSlack cert ξ t' := by
  -- the two exponential factors
  have hm : Real.exp (-ξ * t) ≤ Real.exp (-ξ * t') :=
    Real.exp_le_exp.2 (by nlinarith)
  have hp : Real.exp (ξ * t') ≤ Real.exp (ξ * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htt hξ)
  have hm1 : Real.exp (-ξ * t') ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith)
  have hmpos : 0 < Real.exp (-ξ * t) := Real.exp_pos _
  have hm'pos : 0 < Real.exp (-ξ * t') := Real.exp_pos _
  have hBm := cert.Bminus_pos
  have hlm := cert.lamMinus_pos
  have hlp := cert.lamPlus_pos
  have hcs := cert.cstar_pos
  have hcp := cert.cprime_pos
  have hη₀ := cert.η₀_nonneg
  have hLT := cert.LT_nonneg
  have hBp := cert.Bplus_nonneg
  have hδ := cert.δ_nonneg
  have hηc := cert.ηcut_nonneg
  obtain ⟨hwall, hcutWall, hins, hshort, hthr, hcut⟩ := h
  refine ⟨?_, fun R s => ?_, ?_, fun R => ?_, fun R => ?_, ?_⟩
  · -- (13.18), outer wall
    refine lt_of_lt_of_le hwall ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hBm.le) cert.aWall_pos.le
  · -- (13.18), cut walls
    refine lt_of_lt_of_le (hcutWall R s) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hBm.le) (cert.cutWallLow_pos R s).le
  · -- (13.19)
    refine lt_of_le_of_lt ?_ hins
    apply div_le_div_of_nonneg_right _ hcs.le
    have h1 : cert.η₀ * Real.exp (ξ * t') ≤ cert.η₀ * Real.exp (ξ * t) :=
      mul_le_mul_of_nonneg_left hp hη₀
    have h2 : cert.lamPlus * Real.exp (ξ * t') * cert.LT ≤ cert.lamPlus * Real.exp (ξ * t) * cert.LT :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hlp.le) hLT
    linarith
  · -- (13.20)
    have hmu := cert.markUpper_nonneg R
    have hcl := cert.cutLow_pos R
    have h1 : 2 * (cert.Bplus * Real.exp (ξ * t')) * cert.δ ≤ 2 * (cert.Bplus * Real.exp (ξ * t)) * cert.δ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hBp) zero_le_two) hδ
    have h2 : cert.lamPlus * Real.exp (ξ * t') * (cert.markUpper R + 2 * cert.ηcut) ≤
        cert.lamPlus * Real.exp (ξ * t) * (cert.markUpper R + 2 * cert.ηcut) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hlp.le) (by linarith)
    have h3 : cert.cprime * (cert.lamMinus * Real.exp (-ξ * t)) * cert.cutLow R ≤
        cert.cprime * (cert.lamMinus * Real.exp (-ξ * t')) * cert.cutLow R :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hlm.le) hcp.le) hcl.le
    linarith [hshort R]
  · -- the threshold
    refine lt_of_lt_of_le (hthr R) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hlm.le) (cert.cutLow_pos R).le
  · -- the cutoff
    have hd : 0 < cert.lamMinus * Real.exp (-ξ * t) := mul_pos hlm hmpos
    have hd' : 0 < cert.lamMinus * Real.exp (-ξ * t') := mul_pos hlm hm'pos
    rcases le_or_gt 0 (cert.C * cert.A) with hCA | hCA
    · refine le_trans ?_ hcut
      exact div_le_div_of_nonneg_left hCA hd (mul_le_mul_of_nonneg_left hm hlm.le)
    · refine le_trans ?_ cert.reserve_cutoff
      rw [div_le_div_iff₀ hd' hlm]
      have : cert.lamMinus * Real.exp (-ξ * t') ≤ cert.lamMinus := by
        calc cert.lamMinus * Real.exp (-ξ * t') ≤ cert.lamMinus * 1 :=
              mul_le_mul_of_nonneg_left hm1 hlm.le
          _ = cert.lamMinus := mul_one _
      nlinarith

/-- **The certified set grows with `Λ` and as `κ` shrinks** (`0 < κ' ≤ κ`, `Λ ≤ Λ'`). -/
theorem o1unif_good_mono (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) {Λ Λ' κ κ' : ℝ} (hΛ : Λ ≤ Λ') (hκ' : 0 < κ')
    (hκ : κ' ≤ κ) :
    o1slackGood p D E c c₁ K₀ v σ j z Λ κ ⊆ o1slackGood p D E c c₁ K₀ v σ j z Λ' κ' := by
  rintro h ⟨τ, cert, eX, hτ, hcert, hslack, hmargin, hcont⟩
  have hr : (0 : ℝ) ≤ (64 : ℝ) ^ (j + σ) := (zpow_pos (by norm_num) _).le
  refine ⟨τ, cert, eX, o1unif_tplBnd_mono hΛ hτ, hcert,
    o1unif_slack_mono p.ξ.2.le (by linarith) (by linarith) hslack, ?_, hcont⟩
  rintro x ⟨y, hy, hxy⟩
  exact hmargin ⟨y, hy, hxy.trans (mul_le_mul_of_nonneg_left hκ hr)⟩

/-! ## §2. The bad set and the countable menu -/

/-- **The bad set** of the uniformity at `(Λ, κ)`: marks ∩ scale at `(σ, β, z, j)`, and not certified. This is the
set whose law `O1UniformAt` bounds. -/
def o1unifBad (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev b₂ : ℝ) {K₀ : T18C7Consts}
    (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ) (z : Space p.d) (j : ℤ) (Λ κ : ℝ) :
    Set (Distribution p.d) :=
  o1slackEvent p D E c ARev b₂ G σ β z j ∩ {h | h ∉ o1slackGood p D E c c₁ K₀ G.v σ j z Λ κ}

/-- The bad set only shrinks when `Λ` grows and `κ` shrinks. -/
theorem o1unif_bad_anti (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev b₂ : ℝ)
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ) (z : Space p.d) (j : ℤ)
    {Λ Λ' κ κ' : ℝ} (hΛ : Λ ≤ Λ') (hκ' : 0 < κ') (hκ : κ' ≤ κ) :
    o1unifBad p D E c c₁ ARev b₂ G σ β z j Λ' κ' ⊆ o1unifBad p D E c c₁ ARev b₂ G σ β z j Λ κ :=
  fun _ ⟨hE, hn⟩ => ⟨hE, fun hg => hn (o1unif_good_mono p D E c c₁ K₀ G.v σ j z hΛ hκ' hκ hg)⟩

/-- The menu: `Λ_n = n + 1`, `κ_n = 1/(n+1)`. -/
def o1unifMenuΛ (n : ℕ) : ℝ := (n : ℝ) + 1

/-- The menu: `Λ_n = n + 1`, `κ_n = 1/(n+1)`. -/
def o1unifMenuκ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem o1unifMenuΛ_pos (n : ℕ) : 0 < o1unifMenuΛ n := by unfold o1unifMenuΛ; positivity

theorem o1unifMenuκ_pos (n : ℕ) : 0 < o1unifMenuκ n := by unfold o1unifMenuκ; positivity

theorem o1unifMenuΛ_mono : Monotone o1unifMenuΛ := fun m n hmn => by
  unfold o1unifMenuΛ; exact_mod_cast Nat.add_le_add_right hmn 1

theorem o1unifMenuκ_anti : Antitone o1unifMenuκ := fun m n hmn => by
  unfold o1unifMenuκ
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

/-- **The menu is cofinal**: every `Λ` and every `κ > 0` are dominated by one menu entry. -/
theorem o1unif_menu_cofinal {Λ κ : ℝ} (hκ : 0 < κ) :
    ∃ n : ℕ, Λ ≤ o1unifMenuΛ n ∧ o1unifMenuκ n ≤ κ := by
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge Λ
  obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt hκ
  refine ⟨max n₁ n₂, ?_, ?_⟩
  · unfold o1unifMenuΛ
    have : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left n₁ n₂
    linarith
  · exact (o1unifMenuκ_anti (le_max_right n₁ n₂)).trans hn₂.le

/-- **The menu's bad sets decrease.** -/
theorem o1unif_menuBad_anti (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev b₂ : ℝ)
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ) (z : Space p.d) (j : ℤ) :
    Antitone fun n => o1unifBad p D E c c₁ ARev b₂ G σ β z j (o1unifMenuΛ n) (o1unifMenuκ n) :=
  fun _ _ hmn => o1unif_bad_anti p D E c c₁ ARev b₂ G σ β z j (o1unifMenuΛ_mono hmn)
    (o1unifMenuκ_pos _) (o1unifMenuκ_anti hmn)

/-- Avoiding the bad set at some `(Λ, κ)` with `κ > 0` means avoiding the bad set of some menu entry. -/
theorem o1unif_menu_of_bad (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev b₂ : ℝ)
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ) (z : Space p.d) (j : ℤ)
    {Λ κ : ℝ} (hκ : 0 < κ) : ∃ n : ℕ,
      o1unifBad p D E c c₁ ARev b₂ G σ β z j (o1unifMenuΛ n) (o1unifMenuκ n) ⊆
        o1unifBad p D E c c₁ ARev b₂ G σ β z j Λ κ := by
  obtain ⟨n, hΛ, hκn⟩ := o1unif_menu_cofinal (Λ := Λ) hκ
  exact ⟨n, o1unif_bad_anti p D E c c₁ ARev b₂ G σ β z j hΛ (o1unifMenuκ_pos n) hκn⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1unif_tplBnd_mono
#print axioms PositiveQMetric.o1unif_slack_mono
#print axioms PositiveQMetric.o1unif_good_mono
#print axioms PositiveQMetric.o1unif_bad_anti
#print axioms PositiveQMetric.o1unif_menu_cofinal
#print axioms PositiveQMetric.o1unif_menuBad_anti
#print axioms PositiveQMetric.o1unif_menu_of_bad
