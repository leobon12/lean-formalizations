import StrongConfluence.SelClock

/-!
# The selection problem, part (c), (d): the same path is selected after the insertion of a shortcut
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs StrongConfluence.Tkt
open scoped ENNReal unitInterval

namespace StrongConfluence.Sel
variable {d : ℕ} {ι κ : Type} {Q : Plan d ι κ} {S S' : State d ι κ} {D E : ExtMetric (Space d)} {p q : TPath d} {i k : ι} {j : κ} {ξ : ℝ}

/-- The change of the field at the site `i` with the profile `j`: `S'` is the realization after `(h,b_i) ↦ (h+f_{i,j}, j)`. The metric is weighted by `e^{ξ f_{i,j}}`, the new mark passes its test,
the units and all marks and flags at the OTHER sites are the old ones. Nothing is asked of the flag `𝓔_i` and of the other tests at the site `i`. -/
structure IsInsert (Q : Plan d ι κ) (ξ : ℝ) (i : ι) (j : κ) (S S' : State d ι κ) : Prop where
  D_eq : S'.D = weylMet S.D fun x => Real.exp (ξ * Q.prof i j x)
  s_eq : S'.s = S.s
  mark : S'.b i = some j
  test : S'.IT i j
  mark_ne : ∀ k, k ≠ i → S'.b k = S.b k
  E_ne : ∀ k, k ≠ i → (S'.E k ↔ S.E k)
  test_ne : ∀ k, k ≠ i → ∀ l, S'.IT k l ↔ S.IT k l

/-- A weight which is `1` on `X` does not change `D^{[X]}`. -/
theorem intDist_weylMet_of_one {w : Space d → ℝ} {X : Set (Space d)} (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (h : ∀ z ∈ X, w z = 1) (x y : Space d) :
    intDist (weylMet D w) X x y = intDist D X x y := by
  have h1 := Tkt.intDist_weylMet_le hD hw hpos one_pos (fun z hz => (h z hz).le) x y
  have h2 := Tkt.le_intDist_weylMet hD hw hpos one_pos (fun z hz => (h z hz).ge) x y
  rw [ENNReal.ofReal_one, one_mul] at h1 h2
  exact le_antisymm h1 h2

/-- The speed condition passes from `D` to `E` if lengths on the image of the path do not grow. -/
theorem Timed.of_intDist_le (h : Timed Q D p) (hE : ∀ x y, intDist E (range p.1) x y ≤ intDist D (range p.1) x y) : Timed Q E p :=
  ⟨h.1, h.2, h.3, h.4, h.5, fun u v => (le_intDist.trans (hE _ _)).trans (intDist_range_le h.nonneg h.speed u v)⟩

section
variable (hQ : Q.Good) (hD : Reg S.D) (hξ : 0 ≤ ξ) (hS : IsInsert Q ξ i j S S')
include hQ hD hS

theorem IsInsert.reg : Reg S'.D := by
  rw [hS.D_eq]; exact hD.weyl (Real.continuous_exp.comp ((Plan.continuous_prof hQ i j).const_mul ξ)) fun _ => Real.exp_pos _

theorem IsInsert.intDist_eq {X : Set (Space d)} (h : ∀ z ∈ X, Q.prof i j z = 0) (x y : Space d) : intDist S'.D X x y = intDist S.D X x y := by
  rw [hS.D_eq]
  exact intDist_weylMet_of_one hD (Real.continuous_exp.comp ((Plan.continuous_prof hQ i j).const_mul ξ)) (fun _ => Real.exp_pos _)
    (fun z hz => by change Real.exp (ξ * Q.prof i j z) = 1; rw [h z hz, mul_zero, Real.exp_zero]) x y

/-- The shortcuts at the other sites do not change, for any path. -/
theorem IsInsert.shortcut_iff (hk : k ≠ i) : Q.Shortcut S' p k ↔ Q.Shortcut S p k := by
  have h := hS.intDist_eq hQ hD (X := Q.Sb k) fun z hz => Plan.prof_eq_zero_of_ne hQ (Ne.symm hk) (Plan.Sb_sub hQ hz)
  simp only [Plan.Shortcut, h, hS.s_eq]

omit hD hQ in
theorem IsInsert.active_iff (hk : k ≠ i) (l : κ) : S'.Active k l ↔ S.Active k l := by
  rw [State.Active, State.Active, hS.mark_ne k hk, hS.test_ne k hk l]

/-- Success at the other sites does not change, for any path. -/
theorem IsInsert.success_iff_ne (hk : k ≠ i) : Q.Success S' p k ↔ Q.Success S p k := by
  simp only [Plan.Success, hS.shortcut_iff hQ hD hk, hS.active_iff hk, hS.mark_ne k hk, hS.E_ne k hk, hS.s_eq]

/-- A new success is an old one: at `i` the old mark `0` and `𝓔_i` ask only (i) and (ii). -/
theorem IsInsert.success_old (hb : S.b i = none) (hE : S.E i) (h : Q.Success S' p k) : Q.Success S p k := by
  by_cases hk : k = i
  · subst hk; exact ⟨h.1, hS.s_eq ▸ h.2.1, Or.inl ⟨hb, hE⟩⟩
  · exact (hS.success_iff_ne hQ hD hk).1 h

include hξ in
/-- Every newly admissible path was admissible. -/
theorem IsInsert.adm_old [Finite ι] (hb : S.b i = none) (hE : S.E i) (h : Q.Adm S' p) : Q.Adm S p := by
  have hact : S'.Active i j := ⟨hS.mark, hS.test⟩
  refine ⟨h.timed.of_intDist_le fun x y => ?_, fun k l hkl => ?_, h.count.trans (ncard_le_ncard (fun k hk => hS.success_old hQ hD hb hE hk) (toFinite _))⟩
  · have h1 := Tkt.le_intDist_weylMet hD (Real.continuous_exp.comp ((Plan.continuous_prof hQ i j).const_mul ξ)) (fun _ => Real.exp_pos _) one_pos
      (S := range p.1) (fun z hz => by obtain ⟨u, rfl⟩ := hz; exact Real.one_le_exp (mul_nonneg hξ (h.avoids i j hact u))) x y
    rw [ENNReal.ofReal_one, one_mul] at h1
    rw [hS.D_eq]; exact h1
  · have hk : k ≠ i := fun hk => by rw [hk] at hkl; exact absurd (hb.symm.trans hkl.1) (by simp)
    exact h.avoids k l ((hS.active_iff hk l).2 hkl)

variable (hsuc : Q.Success S p i) (hav : ∀ u, Q.prof i j (p.1 u) = 0) (hsh : Q.Shortcut S' p i)
include hsuc hsh

/-- The old selector has the same successes. -/
theorem IsInsert.success_iff (k : ι) : Q.Success S' p k ↔ Q.Success S p k := by
  by_cases hk : k = i
  · subst hk; exact ⟨fun _ => hsuc, fun _ => ⟨hsuc.1, by rw [hS.s_eq]; exact hsuc.2.1, Or.inr ⟨⟨j, hS.mark, hS.test⟩, hsh⟩⟩⟩
  · exact hS.success_iff_ne hQ hD hk

theorem IsInsert.rank_eq (k : ι) : Q.rank S' p k = Q.rank S p k := by
  simp only [Plan.rank, hS.success_iff hQ hD hsuc hsh]

include hav in
/-- The old selector stays admissible. -/
theorem IsInsert.adm_new (h : Q.Adm S p) : Q.Adm S' p := by
  refine ⟨h.timed.of_intDist_le fun x y => (hS.intDist_eq hQ hD (by rintro z ⟨u, rfl⟩; exact hav u) x y).le, fun k l hkl => ?_, ?_⟩
  · by_cases hk : k = i
    · subst hk
      have h1 : l = j := Option.some_injective _ (hkl.1.symm.trans hS.mark)
      subst h1; exact fun u => (hav u).ge
    · exact h.avoids k l ((hS.active_iff hk l).1 hkl)
  · have h1 : Q.succs S' p = Q.succs S p := ext fun k => hS.success_iff hQ hD hsuc hsh k
    rw [h1]; exact h.count

include hξ hav in
/-- **The selection problem, part (c)**: let `i` be a success without shortcut of the selector `p`, `f_{i,j} = 0` on the image of `p`, and let `p` have a shortcut at `i` after the insertion. Then `p` is the selector
of the new realization, with the same successes in the same order and the same shortcuts at the other sites. (The path is the same, so is its duration.) -/
theorem IsInsert.selector [Finite ι] (hp : Q.IsSelector S p) (hno : ¬ Q.Shortcut S p i) :
    Q.IsSelector S' p ∧ (∀ k, Q.Success S' p k ↔ Q.Success S p k) ∧ (∀ k, Q.rank S' p k = Q.rank S p k) ∧ ∀ k, k ≠ i → (Q.Shortcut S' p k ↔ Q.Shortcut S p k) :=
  ⟨hp.mono (fun _ hq => hS.adm_old hQ hD hξ (Plan.Success.zero S p hsuc hno).1 (Plan.Success.zero S p hsuc hno).2 hq) (hS.adm_new hQ hD hsuc hav hsh hp.1),
    hS.success_iff hQ hD hsuc hsh, hS.rank_eq hQ hD hsuc hsh, fun _ hk => hS.shortcut_iff hQ hD hk⟩

end

/-- **The selection problem, part (d), the gain of a shortcut**: a timed path which is faster than `D(A,B) + g s_i` has no shortcut at `i`. -/
theorem Timed.not_shortcut (hD : S.D.IsLength) (h : Timed Q S.D p) (hfast : ENNReal.ofReal p.2 < intSetDist S.D univ Q.A Q.B + ENNReal.ofReal (Q.g * S.s i)) :
    ¬ Q.Shortcut S p i := by
  rintro ⟨u, v, huv, -, hs⟩
  refine hfast.not_ge ?_
  have huv' : (u : ℝ) ≤ v := huv
  have h0 := h.nonneg
  have h1 : intSetDist S.D univ Q.A Q.B ≤ S.D (p.1 0, p.1 1) := by
    rw [intSetDist_univ hD]; exact (iInf₂_le _ h.left).trans (iInf₂_le _ h.right)
  have h2 := h.speed 0 u
  have h3 := h.speed v 1
  have e1 : |((0 : I) : ℝ) - u| = u := by rw [Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg u.2.1]
  have e2 : |(v : ℝ) - (1 : I)| = 1 - v := by rw [Icc.coe_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 v.2.2)]
  rw [e1] at h2; rw [e2] at h3
  calc intSetDist S.D univ Q.A Q.B + ENNReal.ofReal (Q.g * S.s i)
      ≤ (S.D (p.1 0, p.1 u) + (intDist S.D (Q.Sb i) (p.1 u) (p.1 v) + S.D (p.1 v, p.1 1))) + ENNReal.ofReal (Q.g * S.s i) :=
        add_le_add_left (h1.trans ((S.D.triangle _ (p.1 u) _).trans (add_le_add_right ((S.D.triangle _ (p.1 v) _).trans (add_le_add_left le_intDist _)) _))) _
    _ = S.D (p.1 0, p.1 u) + (intDist S.D (Q.Sb i) (p.1 u) (p.1 v) + ENNReal.ofReal (Q.g * S.s i)) + S.D (p.1 v, p.1 1) := by ring
    _ ≤ ENNReal.ofReal (p.2 * u) + ENNReal.ofReal (p.2 * ((v : ℝ) - u)) + ENNReal.ofReal (p.2 * (1 - v)) := add_le_add (add_le_add h2 hs) h3
    _ = ENNReal.ofReal p.2 := by
      rw [← ENNReal.ofReal_add (mul_nonneg h0 u.2.1) (mul_nonneg h0 (sub_nonneg.2 huv')),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg h0 u.2.1) (mul_nonneg h0 (sub_nonneg.2 huv'))) (mul_nonneg h0 (sub_nonneg.2 v.2.2))]
      congr 1; ring

end StrongConfluence.Sel
