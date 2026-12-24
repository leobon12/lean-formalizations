import StrongConfluence.SpnCube
import StrongConfluence.TktShell
import StrongConfluence.TktWeight

/-!
# The visit spans, part 6: the forms in the definitions of `Nrm*` and `Tkt*`

* `joined_of_crossings`, `joined_of_succ`: a bound for all crossings of the shell `Nrm.shl z r a b`
  (`Tkt.IsCrossing`, `Tkt.ShSucc`) gives `Joined` for the cubes;
* `spanCurve_of_isQuasi`, `spanCurve_of_isQuasi_inMet`, `spanCurve_of_weylMet`,
  `spanCurve_of_isGeo_weylMet`: geodesics as `SpanCurve`.
-/

set_option autoImplicit false
open Set Filter Topology PositiveQMetric NonposCharge HigherDimLFPP.DGZ NonposCharge.Proofs
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace StrongConfluence.Spn

variable {d : ℕ} {D : ExtMetric (Space d)} {P : ℝ → Space d} {L C e κ y : ℝ} {z : Space d}
  {r a b : ℝ}

/-- An arm of the cubic shell is a crossing in the sense of the toolkit, in one of the two directions. -/
theorem IsArm.isCrossing (hab : r * a < r * b) {u v : ℝ}
    (h : IsArm D (cbox z (r * a)) (obox z (r * b)) P u v) :
    Tkt.IsCrossing D (Nrm.cshl z r a b) (lsph z (r * a)) (lsph z (r * b)) P u v ∨
      Tkt.IsCrossing D (Nrm.cshl z r a b) (lsph z (r * b)) (lsph z (r * a)) P u v := by
  obtain ⟨h1, h2, -⟩ := h.cube hab
  rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inr ⟨h.2.1, h.2.2.2.1.ne, h2, h3, h4⟩
  · exact Or.inl ⟨h.2.1, h.2.2.2.1.ne, h2, h3, h4⟩

/-- **From crossings to `Joined`.**  `U` is the set in which the connections run (the open
shell), `E ≤ D_U` the distance used for the curve. -/
theorem joined_of_crossings (hab : r * a < r * b) {U : Set (Space d)}
    {E : Space d → Space d → ℝ≥0∞} (hE : ∀ x x', E x x' ≤ intDist D U x x')
    (h : ∀ (P₁ : ℝ → Space d) (a₁ b₁ : ℝ) (P₂ : ℝ → Space d) (a₂ b₂ : ℝ),
      Tkt.IsCrossing D (Nrm.cshl z r a b) (lsph z (r * a)) (lsph z (r * b)) P₁ a₁ b₁ →
      Tkt.IsCrossing D (Nrm.cshl z r a b) (lsph z (r * a)) (lsph z (r * b)) P₂ a₂ b₂ →
        intSetDist D U (P₁ '' Icc a₁ b₁ ∩ U) (P₂ '' Icc a₂ b₂ ∩ U) ≤
          ENNReal.ofReal κ * (D.len P₁ a₁ b₁ + D.len P₂ a₂ b₂) + ENNReal.ofReal y) :
    Joined D E (cbox z (r * a)) (obox z (r * b)) κ y := by
  -- orient the arms from the inner to the outer sphere
  have orient : ∀ (Q : ℝ → Space d) (u v : ℝ), IsArm D (cbox z (r * a)) (obox z (r * b)) Q u v →
      ∃ Q' : ℝ → Space d,
        Tkt.IsCrossing D (Nrm.cshl z r a b) (lsph z (r * a)) (lsph z (r * b)) Q' u v ∧
        D.len Q' u v = D.len Q u v ∧ Q' '' Icc u v ⊆ Q '' Icc u v := by
    intro Q u v hQ
    obtain ⟨h1, h2, -⟩ := hQ.cube hab
    rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have hQ' := hQ.reverse
      refine ⟨_, ⟨hQ'.2.1, hQ'.2.2.2.1.ne, (hQ'.cube hab).2.1, ?_, ?_⟩,
        D.len_reverse Q hQ.1.le, ?_⟩
      · show Q (u + v - u) ∈ _
        rw [add_sub_cancel_left]; exact h4
      · show Q (u + v - v) ∈ _
        rw [add_sub_cancel_right]; exact h3
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨u + v - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · exact ⟨Q, ⟨hQ.2.1, hQ.2.2.2.1.ne, h2, h3, h4⟩, rfl, subset_rfl⟩
  intro P₁ a₁ b₁ P₂ a₂ b₂ hP₁ hP₂
  obtain ⟨Q₁, h1, l1, s1⟩ := orient P₁ a₁ b₁ hP₁
  obtain ⟨Q₂, h2, l2, s2⟩ := orient P₂ a₂ b₂ hP₂
  have hle := h Q₁ a₁ b₁ Q₂ a₂ b₂ h1 h2
  rw [l1, l2] at hle
  refine le_trans ?_ hle
  refine le_iInf₂ fun x hx => le_iInf₂ fun x' hx' => ?_
  obtain ⟨u, hu, rfl⟩ := s1 hx.1
  obtain ⟨v, hv, rfl⟩ := s2 hx'.1
  exact (iInf₂_le_of_le u hu (iInf₂_le v hv)).trans (hE _ _)

/-- A successful shell: `Joined` with coefficient `C / 2` and no additive term, for `D` itself. -/
theorem joined_of_succ (hab : r * a < r * b) (h : Tkt.ShSucc D z r a b C) :
    Joined D (fun x x' => D (x, x')) (cbox z (r * a)) (obox z (r * b)) (C / 2) 0 :=
  joined_of_crossings hab (fun _ _ => Tkt.le_intDist) fun P₁ a₁ b₁ P₂ a₂ b₂ h1 h2 =>
    (h P₁ a₁ b₁ P₂ a₂ b₂ h1 h2).trans le_self_add

/-- The same for the internal metric of an open `U` which contains the open shell. -/
theorem joined_of_succ_intDist (hab : r * a < r * b) {U : Set (Space d)}
    (hU : Nrm.shl z r a b ⊆ U) (h : Tkt.ShSucc D z r a b C) :
    Joined D (intDist D U) (cbox z (r * a)) (obox z (r * b)) (C / 2) 0 :=
  joined_of_crossings hab (fun x x' => Tkt.intDist_anti hU x x') fun P₁ a₁ b₁ P₂ a₂ b₂ h1 h2 =>
    (h P₁ a₁ b₁ P₂ a₂ b₂ h1 h2).trans le_self_add

/-- A `C`-quasigeodesic of `D`, parametrized by length. -/
theorem spanCurve_of_isQuasi (hD : Tkt.Reg D) (hP : Tkt.IsQuasi D C P 0 L)
    (hu : Tkt.IsArc D univ P L) : SpanCurve D (fun x x' => D (x, x')) P L 1 C 0 :=
  spanCurve_of_quasi hP.curve (isCurve_continuousOn hD hP.curve) hu.len_eq
    fun u v h1 h2 h3 => (hP.bound u v h1 h2 h3).trans le_self_add

/-- A `C`-quasigeodesic of `D_U` in `U`, parametrized by length. -/
theorem spanCurve_of_isQuasi_inMet (hD : Tkt.Reg D) {U : Set (Space d)}
    (hP : Tkt.IsQuasi (Tkt.inMet D U) C P 0 L) (hu : Tkt.IsArc D U P L) :
    SpanCurve D (intDist D U) P L 1 C 0 :=
  spanCurve_of_quasi hu.isCurve (hu.continuousOn hD) hu.len_eq fun u v h1 h2 h3 =>
    (Tkt.len_le_inMet.trans (hP.bound u v h1 h2 h3)).trans
      ((mul_le_mul' le_rfl Tkt.inMet_le_intDist).trans le_self_add)

/-- A path of `wD`-excess at most `e`, parametrized by `wD`-length, `lo ≤ w ≤ Λ`. -/
theorem spanCurve_of_weylMet (hD : Tkt.Reg D) {w : Space d → ℝ} (hw : Continuous w) {lo Λ : ℝ}
    (hlo : 0 < lo) (hwlo : ∀ x, lo ≤ w x) (hwΛ : ∀ x, w x ≤ Λ)
    (hu : Tkt.IsArc (weylMet D w) univ P L)
    (hq : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L →
      ENNReal.ofReal (v - u) ≤ weylMet D w (P u, P v) + ENNReal.ofReal e) :
    SpanCurve D (fun x x' => D (x, x')) P L (1 / lo) Λ e := by
  have hpos : ∀ x, 0 < w x := fun x => hlo.trans_le (hwlo x)
  have heq : weylMet D w = D.weighted w (hw.comp hD.continuous_val) hpos :=
    dite_eq_left ⟨hw.comp hD.continuous_val, hpos⟩
  have hc := ((Tkt.weylMet_curve (P := P) hD hw hpos).1
    ⟨hu.isCurve, by rw [hu.len]; exact ENNReal.ofReal_ne_top⟩).1
  refine spanCurve_of_weighted hD.isLength (hw.comp hD.continuous_val) hpos hlo hwlo hwΛ hc
    (isCurve_continuousOn hD hc) ?_ ?_
  · rw [← heq]; exact hu.len_eq
  · rw [← heq]; exact hq

/-- A geodesic of `wD`. -/
theorem spanCurve_of_isGeo_weylMet (hD : Tkt.Reg D) {w : Space d → ℝ} (hw : Continuous w)
    {lo Λ : ℝ} (hlo : 0 < lo) (hwlo : ∀ x, lo ≤ w x) (hwΛ : ∀ x, w x ≤ Λ)
    (hP : Tkt.IsGeo (weylMet D w) P L) :
    SpanCurve D (fun x x' => D (x, x')) P L (1 / lo) Λ 0 :=
  spanCurve_of_weylMet hD hw hlo hwlo hwΛ hP.isArc fun u v h1 h2 h3 => by
    rw [hP.2 u ⟨h1, h2.trans h3⟩ v ⟨h1.trans h2, h3⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 h2)]
    exact le_self_add

/-- **The count of successful shells, the form with additive excess for dyadic shells** `z + 2^{-j} A(1,2)`, `j = m, m+1, ...`: if those with `good j` are
successful with constant `K` and do not contain the ends of the curve, then
`span (B̄_{2^{1-m-n}}(z)) - e ≤ θ ^ #{good j, j < n} · (span (B̄_{2^{1-m}}(z)) - e)⁺`. -/
theorem span_count_shSucc {A K : ℝ} (hP : SpanCurve D (fun x x' => D (x, x')) P L A C e)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (he : 0 ≤ e) (hK : 0 ≤ K) (m : ℕ) (good : ℕ → Bool)
    (hS : ∀ j, good j → Tkt.ShSucc D z ((1 / 2) ^ (m + j)) 1 2 K)
    (h0 : ∀ j, good j → P 0 ∉ obox z ((1 / 2) ^ (m + j) * 2))
    (hL : ∀ j, good j → P L ∉ obox z ((1 / 2) ^ (m + j) * 2)) (n : ℕ) :
    S15.visitSpan P L (cbox z ((1 / 2) ^ (m + n) * 2)) - e ≤
      factor (C * (K / 2) * A) ^ ((Finset.range n).filter (fun j => good j)).card *
        max (S15.visitSpan P L (cbox z ((1 / 2) ^ m * 2)) - e) 0 := by
  have hlt : ∀ j : ℕ, (1 / 2 : ℝ) ^ (m + j) * 1 < (1 / 2) ^ (m + j) * 2 := fun j =>
    mul_lt_mul_of_pos_left one_lt_two (by positivity)
  exact span_count (F := fun j => cbox z ((1 / 2) ^ (m + j) * 2))
    (K := fun j => cbox z ((1 / 2) ^ (m + j) * 1)) (O := fun j => obox z ((1 / 2) ^ (m + j) * 2))
    hP hA hC he (by positivity) good (fun j hj => joined_of_succ (hlt j) (hS j hj))
    (fun _ => isClosed_cbox z _) (fun _ => isClosed_cbox z _) (fun _ => isOpen_obox z _)
    (fun j => cbox_subset_obox (hlt j)) (fun _ => obox_subset_cbox z _)
    (fun j => by
      show cbox z ((1 / 2) ^ (m + (j + 1)) * 2) ⊆ cbox z ((1 / 2) ^ (m + j) * 1)
      rw [← add_assoc, pow_succ, mul_assoc, one_div_mul_cancel two_ne_zero])
    h0 hL n

end StrongConfluence.Spn
