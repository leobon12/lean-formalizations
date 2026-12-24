import StrongConfluence.TktShell
import StrongConfluence.TktWeight

/-!
# The detour, part 1: templates, test paths, the intersection test

| notion | Lean |
|---|---|
| `O = A(1/4,4)`, `M = A(1/2,7/2)`, `M̄`, `∂M`, `V = A(3/4,13/4)`, `W̄`, `S = A(3/2,5/2)`, `T` at the site `(z,r)` | `tO`, `tM`, `tMb`, `bdM`, `tV`, `tWb`, `tS`, `tT` (arguments `z r`) |
| test path of `E` at the site | `IsTest E z r P L` |
| any two test paths which visit `{g < 0}` intersect | `ITat E z r g`; at the site `(0,1)`: `IT E f` |

The test is defined for metrics, not for fields: "`h+f` passes the test for `f`" is `IT (e^{ξf}·D) f`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs StrongConfluence.Tkt
open scoped ENNReal

namespace StrongConfluence.Det
variable {d : ℕ}

/-! ### Templates at the site `(z,r)` -/

/-- `O = A(1/4,4)` -/
def tO (z : Space d) (r : ℝ) : Set (Space d) := Nrm.shl z r (1 / 4) 4
/-- `M = A(1/2,7/2)` -/
def tM (z : Space d) (r : ℝ) : Set (Space d) := Nrm.shl z r (1 / 2) (7 / 2)
/-- `M̄` -/
def tMb (z : Space d) (r : ℝ) : Set (Space d) := Nrm.cshl z r (1 / 2) (7 / 2)
/-- `∂M = M̄ \ M`, both boundary components -/
def bdM (z : Space d) (r : ℝ) : Set (Space d) := tMb z r \ tM z r
/-- `V = A(3/4,13/4)` -/
def tV (z : Space d) (r : ℝ) : Set (Space d) := Nrm.shl z r (3 / 4) (13 / 4)
/-- `W̄`, `W = A(7/8,25/8)` -/
def tWb (z : Space d) (r : ℝ) : Set (Space d) := Nrm.cshl z r (7 / 8) (25 / 8)
/-- `S = A(3/2,5/2)`, open -/
def tS (z : Space d) (r : ℝ) : Set (Space d) := Nrm.shl z r (3 / 2) (5 / 2)
/-- `T = {5/4 ≤ |x| ≤ 11/4}`, closed -/
def tT (z : Space d) (r : ℝ) : Set (Space d) := Nrm.cshl z r (5 / 4) (11 / 4)

/-- A test path of `E` at the site `(z,r)`: a geodesic of `E_O` with both ends on `∂M` and image in `M̄`. -/
structure IsTest (E : ExtMetric (Space d)) (z : Space d) (r : ℝ) (P : ℝ → Space d) (L : ℝ) : Prop where
  geo : IsGeo (inMet E (tO z r)) P L
  left : P 0 ∈ bdM z r
  right : P L ∈ bdM z r
  mapsTo : MapsTo P (Icc 0 L) (tMb z r)

/-- The intersection test at the site `(z,r)` for the function `g` (`= f((·-z)/r)`): any two test paths which visit `{g < 0}` have a common point. -/
def ITat (E : ExtMetric (Space d)) (z : Space d) (r : ℝ) (g : Space d → ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (L : ℝ) (P' : ℝ → Space d) (L' : ℝ), IsTest E z r P L → IsTest E z r P' L' →
    (∃ s ∈ Icc 0 L, g (P s) < 0) → (∃ s ∈ Icc 0 L', g (P' s) < 0) → ∃ s ∈ Icc 0 L, ∃ s' ∈ Icc 0 L', P s = P' s'

/-- The intersection test for the profile `f`, at the site `(0,1)`. -/
abbrev IT (E : ExtMetric (Space d)) (f : Space d → ℝ) : Prop := ITat E 0 1 f

variable {E E' : ExtMetric (Space d)} {z w : Space d} {r : ℝ} {g f : Space d → ℝ} {P : ℝ → Space d} {L : ℝ} {c ρ : PosReal}

theorem bdM_eq (z : Space d) (r : ℝ) : bdM z r = tMb z r \ tM z r := rfl

theorem isOpen_tO : IsOpen (tO z r) := Nrm.isOpen_shl _ _ _ _
theorem isOpen_tV : IsOpen (tV z r) := Nrm.isOpen_shl _ _ _ _
theorem isOpen_tS : IsOpen (tS z r) := Nrm.isOpen_shl _ _ _ _
theorem isCompact_tMb : IsCompact (tMb z r) := Nrm.isCompact_cshl _ _ _ _
theorem isCompact_tWb : IsCompact (tWb z r) := Nrm.isCompact_cshl _ _ _ _

theorem tMb_subset_tO (hr : 0 < r) : tMb z r ⊆ tO z r := Nrm.cshl_subset_shl z hr (by norm_num) (by norm_num)
theorem tV_subset_tM (hr : 0 < r) : tV z r ⊆ tM z r := Nrm.shl_mono z hr.le (by norm_num) (by norm_num)
theorem tWb_subset_tV (hr : 0 < r) : tWb z r ⊆ tV z r := Nrm.cshl_subset_shl z hr (by norm_num) (by norm_num)
theorem tT_subset_tWb (hr : 0 < r) : tT z r ⊆ tWb z r := Nrm.cshl_mono z hr.le (by norm_num) (by norm_num)
theorem tS_subset_tT (hr : 0 < r) : tS z r ⊆ tT z r := (Nrm.shl_subset_cshl _ _ _ _).trans (Nrm.cshl_mono z hr.le (by norm_num) (by norm_num))

/-- **The test depends on `E_O` only.** -/
theorem itAt_congr (h : inMet E (tO z r) = inMet E' (tO z r)) : ITat E z r g ↔ ITat E' z r g := by
  have h1 : ∀ P L, IsTest E z r P L ↔ IsTest E' z r P L := fun P L => ⟨fun H => ⟨h ▸ H.1, H.2, H.3, H.4⟩, fun H => ⟨h ▸ H.1, H.2, H.3, H.4⟩⟩
  simp only [ITat, h1]

/-- A weight which is `1` on `O` (a shift at another site) does not change the test. -/
theorem itAt_weylMet_of_one {v : Space d → ℝ} (hE : Reg E) (hv : Continuous v) (hpos : ∀ x, 0 < v x) (h : ∀ x ∈ tO z r, v x = 1) :
    ITat (weylMet E v) z r g ↔ ITat E z r g := itAt_congr (inMet_weylMet_of_eq_one hE hv hpos h)

/-! ### Coordinates and factors -/

theorem inMet_affMet (c ρ : PosReal) (w : Space d) (E : ExtMetric (Space d)) (X : Set (Space d)) (x y : Space d) :
    inMet (affMet c ρ w E) X (x, y) = ENNReal.ofReal c * inMet E (affE ρ w '' X) (affE ρ w x, affE ρ w y) := by
  by_cases h : x = y
  · subst h; rw [ExtMetric.self, ExtMetric.self, mul_zero]
  · rw [inMet_of_ne h, inMet_of_ne ((affE ρ w).injective.ne h), affMet_intDist]

theorem image_shl' (w z : Space d) (r a b : ℝ) : affE ρ w '' Nrm.shl z r a b = Nrm.shl (w + (ρ : ℝ) • z) (ρ * r) a b := Nrm.image_shl ρ.2 w z r a b
theorem image_cshl' (w z : Space d) (r a b : ℝ) : affE ρ w '' Nrm.cshl z r a b = Nrm.cshl (w + (ρ : ℝ) • z) (ρ * r) a b := Nrm.image_cshl ρ.2 w z r a b

theorem mem_affE_shl (z x : Space d) (r a b : ℝ) : affE ρ w x ∈ Nrm.shl (w + (ρ : ℝ) • z) (ρ * r) a b ↔ x ∈ Nrm.shl z r a b := Nrm.shl_sim ρ.2
theorem mem_affE_cshl (z x : Space d) (r a b : ℝ) : affE ρ w x ∈ Nrm.cshl (w + (ρ : ℝ) • z) (ρ * r) a b ↔ x ∈ Nrm.cshl z r a b := Nrm.cshl_sim ρ.2

/-- Test paths in other coordinates; the clock is multiplied by the factor. -/
theorem isTest_affMet_iff : IsTest (affMet c ρ w E) z r P L ↔ IsTest E (w + (ρ : ℝ) • z) (ρ * r) (fun s => affE ρ w (P (c * s))) (L / c) := by
  have hc : (0 : ℝ) < c := c.2
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have himg : affE ρ w '' tO z r = tO (w + (ρ : ℝ) • z) (ρ * r) := image_shl' w z r _ _
  have hmem : ∀ s, s ∈ Icc 0 (L / c) → (c : ℝ) * s ∈ Icc 0 L := fun s hs => ⟨mul_nonneg hc.le hs.1, by have := (le_div_iff₀ hc).1 hs.2; linarith⟩
  have hmem' : ∀ s, s ∈ Icc 0 L → s / c ∈ Icc 0 (L / c) := fun s hs => ⟨div_nonneg hs.1 hc.le, div_le_div_of_nonneg_right hs.2 hc.le⟩
  have hcs : ∀ s : ℝ, (c : ℝ) * (s / c) = s := fun s => mul_div_cancel₀ s hc.ne'
  have hbd : ∀ x, affE ρ w x ∈ bdM (w + (ρ : ℝ) • z) (ρ * r) ↔ x ∈ bdM z r := fun x => and_congr (mem_affE_cshl z x r _ _) (not_congr (mem_affE_shl z x r _ _))
  have hbar : ∀ x, affE ρ w x ∈ tMb (w + (ρ : ℝ) • z) (ρ * r) ↔ x ∈ tMb z r := fun x => mem_affE_cshl z x r _ _
  have hgeo : IsGeo (inMet (affMet c ρ w E) (tO z r)) P L ↔ IsGeo (inMet E (tO (w + (ρ : ℝ) • z) (ρ * r))) (fun s => affE ρ w (P (c * s))) (L / c) := by
    rw [← himg]
    refine and_congr ⟨fun h => div_nonneg h hc.le, fun h => by have := mul_nonneg hc.le h; rwa [hcs] at this⟩ ⟨fun h s hs t ht => ?_, fun h s hs t ht => ?_⟩
    · have h1 := h _ (hmem s hs) _ (hmem t ht)
      rw [inMet_affMet, ← mul_sub, abs_mul, abs_of_pos hc, ENNReal.ofReal_mul hc.le] at h1
      exact (ENNReal.mul_right_inj hc0 ENNReal.ofReal_ne_top).1 h1
    · have h1 := h _ (hmem' s hs) _ (hmem' t ht)
      simp only [hcs] at h1
      rw [inMet_affMet, h1, ← ENNReal.ofReal_mul hc.le, ← sub_div, abs_div, abs_of_pos hc, hcs]
  constructor
  · intro h
    exact ⟨hgeo.1 h.1, by rw [hbd, mul_zero]; exact h.2, by rw [hbd, hcs]; exact h.3, fun s hs => (hbar _).2 (h.4 (hmem s hs))⟩
  · intro h
    refine ⟨hgeo.2 h.1, by have := h.2; rwa [hbd, mul_zero] at this, by have := h.3; rwa [hbd, hcs] at this, fun s hs => ?_⟩
    have := h.4 (hmem' s hs)
    rwa [hbar, hcs] at this

theorem itAt_affMet_iff : ITat (affMet c ρ w E) z r (fun x => g (affE ρ w x)) ↔ ITat E (w + (ρ : ℝ) • z) (ρ * r) g := by
  have hc : (0 : ℝ) < c := c.2
  have hcs : ∀ s : ℝ, (c : ℝ) * (s / c) = s := fun s => mul_div_cancel₀ s hc.ne'
  have hsc : ∀ s : ℝ, (c : ℝ) * s / c = s := fun s => mul_div_cancel_left₀ s hc.ne'
  constructor
  · intro H P L P' L' h h' hs hs'
    -- the paths in the other coordinates
    have back : ∀ (P : ℝ → Space d) (L : ℝ), IsTest E (w + (ρ : ℝ) • z) (ρ * r) P L → IsTest (affMet c ρ w E) z r (fun s => (affE ρ w).symm (P (s / c))) (c * L) := fun P L h => by
      rw [isTest_affMet_iff]; simpa only [Equiv.apply_symm_apply, hsc] using h
    have vis : ∀ (P : ℝ → Space d) (L : ℝ), (∃ s ∈ Icc 0 L, g (P s) < 0) → ∃ s ∈ Icc 0 (c * L), g (affE ρ w ((affE ρ w).symm (P (s / c)))) < 0 := by
      rintro P L ⟨s, hs, hg⟩
      exact ⟨c * s, ⟨mul_nonneg hc.le hs.1, mul_le_mul_of_nonneg_left hs.2 hc.le⟩, by rwa [Equiv.apply_symm_apply, hsc]⟩
    obtain ⟨s, hs, s', hs', he⟩ := H _ _ _ _ (back P L h) (back P' L' h') (vis P L hs) (vis P' L' hs')
    have hm : ∀ {s L : ℝ}, s ∈ Icc 0 (c * L) → s / c ∈ Icc 0 L := fun {s L} hs => ⟨div_nonneg hs.1 hc.le, (div_le_iff₀ hc).2 (by linarith [hs.2])⟩
    exact ⟨_, hm hs, _, hm hs', (affE ρ w).symm.injective he⟩
  · intro H P L P' L' h h' hs hs'
    have vis : ∀ (P : ℝ → Space d) (L : ℝ), (∃ s ∈ Icc 0 L, g (affE ρ w (P s)) < 0) → ∃ s ∈ Icc 0 (L / c), g (affE ρ w (P (c * s))) < 0 := by
      rintro P L ⟨s, hs, hg⟩
      exact ⟨s / c, ⟨div_nonneg hs.1 hc.le, div_le_div_of_nonneg_right hs.2 hc.le⟩, by rwa [hcs]⟩
    obtain ⟨s, hs, s', hs', he⟩ := H _ _ _ _ (isTest_affMet_iff.1 h) (isTest_affMet_iff.1 h') (vis P L hs) (vis P' L' hs')
    have hm : ∀ {s L : ℝ}, s ∈ Icc 0 (L / c) → (c : ℝ) * s ∈ Icc 0 L := fun {s L} hs => ⟨mul_nonneg hc.le hs.1, by have := (le_div_iff₀ hc).1 hs.2; linarith⟩
    exact ⟨_, hm hs, _, hm hs', (affE ρ w).injective he⟩

/-- **`IT(cE, f) ⟺ IT(E, f)`**, `c > 0`, at every site. -/
theorem itAt_smulMet_iff : ITat (smulMet c E) z r g ↔ ITat E z r g := by
  have h := itAt_affMet_iff (c := c) (ρ := 1) (w := 0) (E := E) (z := z) (r := r) (g := g)
  have h1 : ∀ x : Space d, affE (1 : PosReal) (0 : Space d) x = x := fun x => by rw [affE_one_zero]; rfl
  simp only [h1, Positive.val_one, one_smul, zero_add, one_mul] at h
  exact h

/-- **The test at a site is the test at `(0,1)` in the coordinates `z + r·`**: if `D(z+ru, z+rv) = σ E(u,v)`, then `D` passes at `(z,r)` for `f((·-z)/r)` iff `E` passes for `f`. -/
theorem itAt_site_iff {D : ExtMetric (Space d)} {σ : PosReal} (h : ∀ u v, D (z + (ρ : ℝ) • u, z + (ρ : ℝ) • v) = ENNReal.ofReal σ * E (u, v)) :
    ITat D z ρ (fun x => f ((ρ : ℝ)⁻¹ • (x - z))) ↔ IT E f := by
  have h1 : affMet 1 ρ z D = smulMet σ E := ExtMetric.ext fun p => by
    obtain ⟨u, v⟩ := p
    rw [affMet_apply, smulMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul, h]
  have h2 := itAt_affMet_iff (c := 1) (ρ := ρ) (w := z) (E := D) (z := 0) (r := 1) (g := fun x => f ((ρ : ℝ)⁻¹ • (x - z)))
  have h3 : ∀ x, (ρ : ℝ)⁻¹ • (affE ρ z x - z) = x := fun x => (affE ρ z).symm_apply_apply x
  simp only [h3, smul_zero, add_zero, mul_one] at h2
  rw [← h2, h1, itAt_smulMet_iff]

end StrongConfluence.Det
