import AlmostSureLFPP.SolGeo

/-!
# Step B4a (solid sets), part 2: the deterministic construction

`Shl F z r s Λ`: the shell `A_r(z)` is good for `F` with unit `s` (solid cubes and contact). `Many F Λ R lo hi S`: near every point of `Q_R` there is a good shell of radius in `[lo,hi]` and unit `≤ S`.
A good shell of the first group near `x` gives two points `p₀, p₁` at distance `≥ lo'`, joined in `U`. Let `q` be reached from both at cost `≤ L`. One of `p₀, p₁` is far from `q`; the curve from `q` to it contains an arm of a small good shell near `q`; the shell has a curve between two solid cubes, which contains an arm too, and ends
nearer to the way point. Contact joins them: the new point is reached at cost `≤ 11Λ² L`. The number of steps is bounded.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open NonposCharge.Proofs.Bind (cbox_symm cbox_trans cbox_le cbox_sub_cbox self_mem_cbox intDist_comm intDist_triangle intDist_self intDist_le_len_sub)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Sol
variable {d : ℕ}

/-- the shell `A_r(z)` is good for `F` with the unit `s` -/
structure Shl (F : ExtMetric (Space d)) (z : Space d) (r s Λ : ℝ) : Prop where
  solid : ∀ w ∈ solidCtr d, ∀ w' ∈ solidCtr d, intSetDist F (buf z r) (cbox (z + r • w) (r / 16)) (cbox (z + r • w') (r / 16)) ≤ ENNReal.ofReal (Λ * s)
  contact : Contact F z r Λ

/-- near every point of `Q_R` there is a good shell with radius in `[lo,hi]` and unit `≤ S` -/
def Many (F : ExtMetric (Space d)) (Λ R lo hi S : ℝ) : Prop :=
  ∀ q ∈ cbox (0 : Space d) R, ∃ (z : Space d) (r s : ℝ), q ∈ cbox z (r / 20) ∧ lo ≤ r ∧ r ≤ hi ∧ s ≤ S ∧ Shl F z r s Λ

/-! ### Solid cubes of the list -/

/-- the constant vector -/
def cst (d : ℕ) (c : ℝ) : Space d := WithLp.toLp 2 fun _ => c

/-- a point of the lattice with coordinates `≤ 34/16`, one of them `±34/16` (or one between) -/
theorem mem_solidCtr {w : Space d} (k : Fin d → ℤ) (hk : ∀ i, w i = k i / 16) (h1 : ∀ i, |(k i : ℝ)| ≤ 34) (h2 : ∃ i, 14 ≤ |(k i : ℝ)|) : w ∈ solidCtr d := by
  refine ⟨⟨k, hk⟩, fun y hy => ⟨fun i => ?_, fun h => ?_⟩⟩
  · have h3 := abs_le.1 (hy i); have h4 := abs_le.1 (h1 i)
    rw [hk i] at h3
    rw [PiLp.zero_apply, sub_zero, abs_lt]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  · obtain ⟨i, hi⟩ := h2
    have h3 := abs_le.1 (hy i); have h4 := abs_le.1 (h i)
    rw [hk i] at h3
    rw [PiLp.zero_apply, sub_zero] at h4
    rcases le_abs.1 hi with h5 | h5 <;> linarith [h3.1, h3.2, h4.1, h4.2]

theorem inner_mem (hd : 1 ≤ d) : cst d (14 / 16) ∈ solidCtr d :=
  mem_solidCtr (fun _ => 14) (fun _ => by simp [cst]) (fun _ => by norm_num) ⟨⟨0, hd⟩, by norm_num⟩

theorem outer_mem (hd : 1 ≤ d) : cst d (34 / 16) ∈ solidCtr d :=
  mem_solidCtr (fun _ => 34) (fun _ => by simp [cst]) (fun _ => by norm_num) ⟨⟨0, hd⟩, by norm_num⟩

theorem coord (z w : Space d) (r : ℝ) (i : Fin d) : (z + r • w) i = z i + r * w i := by simp

theorem inner_sub {z x : Space d} {r : ℝ} (hr : 0 < r) (hx : x ∈ cbox (z + r • cst d (14 / 16)) (r / 16)) : x ∈ obox z r := fun i => by
  have h := abs_le.1 (hx i)
  rw [coord] at h
  simp only [cst] at h
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

/-- **The solid cube in the direction of a way point**: `v` is the vector to it. -/
theorem exists_dir {v : Space d} {r : ℝ} (hr : 0 < r) (hv : ∃ i, 2.9 * r ≤ |v i|) : ∃ w ∈ solidCtr d, (∃ i, 34 / 16 ≤ |w i|) ∧ ∀ i, |r * w i - v i| ≤ max (r / 16) (|v i| - 34 / 16 * r) := by
  set k : Fin d → ℤ := fun i => max (-34) (min 34 ⌊16 * v i / r⌋) with hk
  set w : Space d := WithLp.toLp 2 fun i => (k i : ℝ) / 16 with hw
  have hk1 : ∀ i, |(k i : ℝ)| ≤ 34 := fun i => by
    rw [abs_le]; constructor
    · exact_mod_cast le_max_left (-34 : ℤ) _
    · exact_mod_cast max_le (by norm_num) (min_le_left (34 : ℤ) _)
  have h16 : ∀ i, 16 * v i / r * r = 16 * v i := fun i => div_mul_cancel₀ _ hr.ne'
  have hbig : ∀ i, 34 * r ≤ 16 * v i → k i = 34 := fun i h => by
    have h1 : (34 : ℤ) ≤ ⌊16 * v i / r⌋ := Int.le_floor.2 (by rw [le_div_iff₀ hr]; exact_mod_cast h)
    simp only [hk, min_eq_left h1]; norm_num
  have hsml : ∀ i, 16 * v i ≤ -(34 * r) → k i = -34 := fun i h => by
    have h1 : ⌊16 * v i / r⌋ ≤ (-34 : ℤ) := by
      have h2 : 16 * v i / r ≤ -34 := by rw [div_le_iff₀ hr]; linarith
      have h3 : ((⌊16 * v i / r⌋ : ℤ) : ℝ) ≤ ((-34 : ℤ) : ℝ) := by push_cast; exact (Int.floor_le _).trans h2
      exact Int.cast_le.1 h3
    simp only [hk]; exact max_eq_left ((min_le_right _ _).trans h1)
  have hf : ∃ i, |(k i : ℝ)| = 34 := by
    obtain ⟨i, hi⟩ := hv
    refine ⟨i, ?_⟩
    rcases le_abs.1 hi with h | h
    · rw [hbig i (by linarith)]; norm_num
    · rw [hsml i (by linarith)]; norm_num
  refine ⟨w, mem_solidCtr k (fun i => rfl) hk1 (hf.imp fun i h => by rw [h]; norm_num), hf.imp fun i h => ?_, fun i => ?_⟩
  · change _ ≤ |(k i : ℝ) / 16|
    rw [abs_div, h]; norm_num
  · change |r * ((k i : ℝ) / 16) - v i| ≤ _
    rcases le_total (34 * r) (16 * v i) with h | h
    · refine le_max_of_le_right ?_
      rw [hbig i h, abs_of_nonneg (by linarith : 0 ≤ v i), abs_le]
      push_cast
      constructor <;> linarith
    rcases le_total (16 * v i) (-(34 * r)) with h' | h'
    · refine le_max_of_le_right ?_
      rw [hsml i h', abs_of_nonpos (by linarith : v i ≤ 0), abs_le]
      push_cast
      constructor <;> linarith
    · refine le_max_of_le_left ?_
      have h1 : k i = ⌊16 * v i / r⌋ := by
        have h2 : (-34 : ℤ) ≤ ⌊16 * v i / r⌋ := Int.le_floor.2 (by rw [le_div_iff₀ hr]; push_cast; linarith)
        have h3 : ⌊16 * v i / r⌋ ≤ (34 : ℤ) := by
          have h2 : 16 * v i / r ≤ 34 := by rw [div_le_iff₀ hr]; linarith
          have h3 : ((⌊16 * v i / r⌋ : ℤ) : ℝ) ≤ ((34 : ℤ) : ℝ) := by push_cast; exact (Int.floor_le _).trans h2
          exact Int.cast_le.1 h3
        simp only [hk, min_eq_right h3, max_eq_right h2]
      have h2 := mul_le_mul_of_nonneg_right (Int.floor_le (16 * v i / r)) hr.le
      have h3 := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (16 * v i / r)).le hr.le
      rw [h16, ← h1] at h2
      rw [h16, ← h1, add_mul, one_mul] at h3
      rw [abs_le]; constructor <;> linarith

/-! ### One step -/

/-- both points are at distance `≤ L` from `q` in `U` -/
def Inv (F : ExtMetric (Space d)) (U : Set (Space d)) (p₀ p₁ q : Space d) (L : ℝ) : Prop := intDist F U p₀ q ≤ ENNReal.ofReal L ∧ intDist F U p₁ q ≤ ENNReal.ofReal L

variable {F : ExtMetric (Space d)} {U : Set (Space d)}

/-- a curve between two solid cubes of a good shell -/
theorem Shl.curve {z : Space d} {r s Λ S : ℝ} (h : Shl F z r s Λ) (hΛ : 1 ≤ Λ) (hS : 0 < S) (hs : s ≤ S) {w w' : Space d} (hw : w ∈ solidCtr d) (hw' : w' ∈ solidCtr d) :
    ∃ (Q : ℝ → Space d) (l : ℝ), F.IsCurve Q 0 l ∧ MapsTo Q (Icc 0 l) (buf z r) ∧ Q 0 ∈ cbox (z + r • w) (r / 16) ∧ Q l ∈ cbox (z + r • w') (r / 16) ∧ F.len Q 0 l ≤ ENNReal.ofReal (2 * Λ * S) := by
  have h1 : intSetDist F (buf z r) (cbox (z + r • w) (r / 16)) (cbox (z + r • w') (r / 16)) < ENNReal.ofReal (2 * Λ * S) :=
    (h.solid w hw w' hw').trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith))
  simp only [intSetDist, iInf_lt_iff] at h1
  obtain ⟨x, hx, y, hy, hxy⟩ := h1
  obtain ⟨Q, l, h2, h3, h4, h5, h6⟩ := exists_curve hxy
  exact ⟨Q, l, h2, h3, h4 ▸ hx, h5 ▸ hy, h6.le⟩

/-- From a point `q` near the centre, reached from the far point `p`, to a solid cube outside the shell. -/
theorem join (hF : EucCont F) {z p q : Space d} {r s Λ S L : ℝ} (h : Shl F z r s Λ) (hΛ : 1 ≤ Λ) (hr : 0 < r) (hL : 0 < L) (hSL : S ≤ L) (hU : buf z r ⊆ U)
    (hq : q ∈ obox z r) (hp : p ∉ obox z (2 * r)) (hpq : intDist F U p q ≤ ENNReal.ofReal L)
    {Q : ℝ → Space d} {l : ℝ} (hQ : F.IsCurve Q 0 l) (hQU : MapsTo Q (Icc 0 l) (buf z r)) (hQ0 : Q 0 ∈ obox z r) (hQl : Q l ∉ obox z (2 * r)) (hQL : F.len Q 0 l ≤ ENNReal.ofReal (2 * Λ * S)) :
    intDist F U p (Q l) ≤ ENNReal.ofReal (9 * Λ ^ 2 * L) := by
  have hΛ0 : 0 < Λ := by linarith
  have h1 : intDist F U q p < ENNReal.ofReal (2 * L) := by
    rw [intDist_comm]; exact hpq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  obtain ⟨P, m, hP, hPU, hP0, hPm, hPL⟩ := exists_curve h1
  obtain ⟨u, v, hu, huv, hv, hA⟩ := exists_arm hF hP (ne_top_of_lt hPL) hr (hP0 ▸ hq) (hPm ▸ hp)
  obtain ⟨u', v', hu', huv', hv', hA'⟩ := exists_arm hF hQ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQL) hr hQ0 hQl
  have h2 : intSetDist F (buf z r) (tr P u v) (tr Q u' v') < ENNReal.ofReal (5 * Λ ^ 2 * L) := by
    refine (h.contact _ _ _ _ _ _ hA hA').trans_lt ?_
    refine (mul_le_mul_right (add_le_add ((Bind.len_mono F P hu hv).trans hPL.le) ((Bind.len_mono F Q hu' hv').trans hQL)) _).trans_lt ?_
    have h3 : 2 * Λ * S ≤ 2 * Λ * L := by gcongr
    have h4 : ENNReal.ofReal (2 * L) + ENNReal.ofReal (2 * Λ * S) ≤ ENNReal.ofReal (2 * L + 2 * Λ * L) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]; gcongr
    refine (mul_le_mul_right h4 _).trans_lt ?_
    rw [← ENNReal.ofReal_mul hΛ0.le]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have h5 : Λ * L ≤ Λ ^ 2 * L := by gcongr; nlinarith
    have h6 : 0 < Λ ^ 2 * L := by positivity
    nlinarith
  simp only [intSetDist, iInf_lt_iff] at h2
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := h2
  have e1 : intDist F U p (P a) ≤ ENNReal.ofReal (2 * L) := by
    rw [← hPm]
    exact (intDist_le_len_sub hP hPU (right_mem_Icc.2 hP.1) ⟨hu.trans ha.1, ha.2.trans hv⟩).trans hPL.le
  have e2 : intDist F U (P a) (Q b) ≤ ENNReal.ofReal (5 * Λ ^ 2 * L) := (Bind.intDist_anti F hU _ _).trans hab.le
  have e3 : intDist F U (Q b) (Q l) ≤ ENNReal.ofReal (2 * Λ * L) :=
    (intDist_le_len_sub hQ (hQU.mono_right hU) ⟨hu'.trans hb.1, hb.2.trans hv'⟩ (right_mem_Icc.2 hQ.1)).trans (hQL.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  refine (intDist_triangle F U _ (P a) _).trans ((add_le_add e1 ((intDist_triangle F U _ (Q b) _).trans (add_le_add e2 e3))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : Λ * L ≤ Λ ^ 2 * L := by gcongr; nlinarith
  have h6 : L ≤ Λ * L := by nlinarith
  nlinarith

/-- the cost factor of one step -/
def fac (Λ : ℝ) : ℝ := 11 * Λ ^ 2

theorem one_le_fac {Λ : ℝ} (hΛ : 1 ≤ Λ) : 1 ≤ fac Λ := by rw [fac]; nlinarith

theorem Inv.mono {p₀ p₁ q : Space d} {L L' : ℝ} (h : Inv F U p₀ p₁ q L) (hL : L ≤ L') : Inv F U p₀ p₁ q L' :=
  ⟨h.1.trans (ENNReal.ofReal_le_ofReal hL), h.2.trans (ENNReal.ofReal_le_ofReal hL)⟩

/-- **One step** towards `p`. -/
theorem advance (hd : 1 ≤ d) (hF : EucCont F) {p₀ p₁ p q : Space d} {Λ R lo hi S L t : ℝ} (hM : Many F Λ R lo hi S) (hΛ : 1 ≤ Λ) (hlo : 0 < lo) (hhi : 0 < hi) (hS : 0 < S) (hSL : S ≤ L)
    (hfar : ∀ q, p₀ ∉ obox q (3 * hi) ∨ p₁ ∉ obox q (3 * hi)) (hq : q ∈ cbox p t) (hpU : cbox p (t + 3 * hi) ⊆ U ∩ cbox 0 R) (h : Inv F U p₀ p₁ q L) :
    ∃ q', q' ∈ cbox p (max (3 * hi) (t - lo)) ∧ Inv F U p₀ p₁ q' (fac Λ * L) := by
  have hL : 0 < L := by linarith
  by_cases hnear : q ∈ cbox p (3 * hi)
  · exact ⟨q, cbox_le hnear (le_max_left _ _), h.mono (by nlinarith [one_le_fac hΛ])⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, 3 * hi < |q i - p i| := by
    by_contra! h'; exact hnear h'
  obtain ⟨z, r, s, hqz, h1, h2, hs, hz⟩ := hM q (hpU (cbox_le hq (by linarith))).2
  have hr : 0 < r := by linarith
  have hzt : ∀ i, |p i - z i| ≤ t + r / 20 := fun i => by
    have h3 := abs_le.1 (hq i); have h4 := abs_le.1 (hqz i)
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  obtain ⟨w, hw, ⟨i₁, hi₁⟩, hwd⟩ := exists_dir (v := p - z) hr ⟨i₀, by
    have h4 := abs_le.1 (hqz i₀)
    rw [PiLp.sub_apply]
    rcases lt_abs.1 hi₀ with h3 | h3
    · exact le_abs.2 (Or.inr (by linarith [h4.1, h4.2]))
    · exact le_abs.2 (Or.inl (by linarith [h4.1, h4.2]))⟩
  obtain ⟨Q, l, hQ, hQU, hQ0, hQl, hQL⟩ := hz.curve hΛ hS hs (inner_mem hd) hw
  have hbU : buf z r ⊆ U := fun x hx => (hpU fun i => by
    have h3 := abs_lt.1 (hx.1 i); have h4 := abs_le.1 (hqz i); have h5 := abs_le.1 (hq i)
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]).1
  have hout : Q l ∉ obox z (2 * r) := fun hx => by
    have h3 := abs_lt.1 (hx i₁); have h4 := abs_le.1 (hQl i₁)
    rw [coord] at h4
    rcases le_abs.1 hi₁ with h5 | h5
    · have := mul_le_mul_of_nonneg_left h5 hr.le
      linarith [h3.1, h3.2, h4.1, h4.2]
    · have := mul_le_mul_of_nonneg_left h5 hr.le
      linarith [h3.1, h3.2, h4.1, h4.2]
  have hqin : q ∈ obox z r := fun i => (hqz i).trans_lt (by linarith)
  have hfz : ∀ p' : Space d, p' ∉ obox q (3 * hi) → p' ∉ obox z (2 * r) := fun p' hp' hx => hp' fun i => by
    have h3 := abs_lt.1 (hx i); have h4 := abs_le.1 (hqz i)
    rw [abs_lt]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have key : ∀ p' : Space d, p' ∉ obox q (3 * hi) → intDist F U p' q ≤ ENNReal.ofReal L → intDist F U p' (Q l) ≤ ENNReal.ofReal (9 * Λ ^ 2 * L) := fun p' hp' hL' =>
    join hF hz hΛ hr hL hSL hbU hqin (hfz p' hp') hL' hQ hQU (inner_sub hr hQ0) hout hQL
  have oth : ∀ p' p'' : Space d, intDist F U p' q ≤ ENNReal.ofReal L → intDist F U p'' q ≤ ENNReal.ofReal L → intDist F U p' (Q l) ≤ ENNReal.ofReal (9 * Λ ^ 2 * L) → intDist F U p'' (Q l) ≤ ENNReal.ofReal (fac Λ * L) := fun p' p'' e1 e2 e3 => by
    rw [intDist_comm] at e1
    refine (intDist_triangle F U _ q _).trans ((add_le_add e2 ((intDist_triangle F U _ p' _).trans (add_le_add e1 e3))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : L ≤ Λ ^ 2 * L := by nlinarith [one_le_pow₀ (n := 2) hΛ]
    rw [fac]; linarith
  have hfac : 9 * Λ ^ 2 * L ≤ fac Λ * L := by rw [fac]; have : 0 < Λ ^ 2 * L := by positivity
                                              linarith
  refine ⟨Q l, fun i => ?_, ?_⟩
  · have h3 := hwd i
    have h4 := hQl i
    rw [coord] at h4
    rw [PiLp.sub_apply] at h3
    have h5 := abs_add_le (Q l i - (z i + r * w i)) (r * w i - (p i - z i))
    rw [show Q l i - (z i + r * w i) + (r * w i - (p i - z i)) = Q l i - p i by ring] at h5
    have h6 := hzt i
    rcases le_max_iff.1 h3 with h7 | h7
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  · rcases hfar q with hp | hp
    · have h3 := key p₀ hp h.1
      exact ⟨h3.trans (ENNReal.ofReal_le_ofReal hfac), oth p₀ p₁ h.1 h.2 h3⟩
    · have h3 := key p₁ hp h.2
      exact ⟨oth p₁ p₀ h.2 h.1 h3, h3.trans (ENNReal.ofReal_le_ofReal hfac)⟩

/-- `n` steps towards `p`. -/
theorem iterate (hd : 1 ≤ d) (hF : EucCont F) {p₀ p₁ p q : Space d} {Λ R lo hi S L t : ℝ} (hM : Many F Λ R lo hi S) (hΛ : 1 ≤ Λ) (hlo : 0 < lo) (hhi : 0 < hi) (hS : 0 < S) (hSL : S ≤ L)
    (hfar : ∀ q, p₀ ∉ obox q (3 * hi) ∨ p₁ ∉ obox q (3 * hi)) (ht : 3 * hi ≤ t) (hq : q ∈ cbox p t) (hpU : cbox p (t + 3 * hi) ⊆ U ∩ cbox 0 R) (h : Inv F U p₀ p₁ q L) (n : ℕ) :
    ∃ q', q' ∈ cbox p (max (3 * hi) (t - n * lo)) ∧ Inv F U p₀ p₁ q' (fac Λ ^ n * L) := by
  have hf := one_le_fac hΛ
  induction n with
  | zero => exact ⟨q, cbox_le hq (by simp), by simpa using h⟩
  | succ n ih =>
    obtain ⟨q', h1, h2⟩ := ih
    have h0 : (0 : ℝ) ≤ n * lo := by positivity
    have h3 : max (3 * hi) (t - n * lo) ≤ t := max_le ht (by linarith)
    have h4 : S ≤ fac Λ ^ n * L := hSL.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hf))
    obtain ⟨q'', h5, h6⟩ := advance hd hF hM hΛ hlo hhi hS h4 hfar h1 ((Bind.cbox_sub_cbox (self_mem_cbox p le_rfl) (by linarith)).trans hpU) h2
    refine ⟨q'', cbox_le h5 (max_le (le_max_left _ _) ?_), by rw [pow_succ', mul_assoc]; exact h6⟩
    push_cast
    rcases le_total (3 * hi) (t - n * lo) with h7 | h7
    · rw [max_eq_right h7]; exact (by linarith : _ ≤ t - (n + 1) * lo).trans (le_max_right _ _)
    · rw [max_eq_left h7]; exact (by linarith : _ ≤ 3 * hi).trans (le_max_left _ _)

/-- **Along a chain of way points.** -/
theorem along (hd : 1 ≤ d) (hF : EucCont F) {p₀ p₁ x : Space d} {Λ δ lo hi S L : ℝ} (hM : Many F Λ δ⁻¹ lo hi S) (hΛ : 1 ≤ Λ) (hlo : 0 < lo) (hhi : 0 < hi) (hS : 0 < S) (hSL : S ≤ L)
    (hfar : ∀ q, p₀ ∉ obox q (3 * hi) ∨ p₁ ∉ obox q (3 * hi)) (hδ : 6 * hi ≤ δ) (hδ1 : δ ≤ 1) {N : ℕ} (hN : 2 ≤ N * lo) {q : Space d} (hq : q ∈ cbox x (3 * hi)) (h : Inv F U p₀ p₁ q L) :
    ∀ {n : ℕ} {y : Space d}, Ch U δ x n y → ∃ q', q' ∈ cbox y (3 * hi) ∧ Inv F U p₀ p₁ q' (fac Λ ^ (N * n) * L)
  | 0, y, hc => ⟨q, hc.1 ▸ hq, by simpa using h⟩
  | n + 1, y, ⟨u, hc, s, h1, h2, h3, h4⟩ => by
    obtain ⟨q', h5, h6⟩ := along hd hF hM hΛ hlo hhi hS hSL hfar hδ hδ1 hN hq h hc
    have h7 : S ≤ fac Λ ^ (N * n) * L := hSL.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (one_le_fac hΛ)))
    obtain ⟨q'', h8, h9⟩ := iterate hd hF (p := y) (t := s + 3 * hi) hM hΛ hlo hhi hS h7 hfar (by linarith) (cbox_le (cbox_trans h5 h3) (by linarith)) (fun w hw => h4 (cbox_le hw (by linarith))) h6 N
    refine ⟨q'', cbox_le h8 (max_le le_rfl (by linarith)), ?_⟩
    rw [← mul_assoc, ← pow_add] at h9
    rwa [mul_add, mul_one, add_comm (N * n)]

/-- **Solid cubes are joined**, deterministic part: two groups of good shells, `6 hi ≤ lo'`. -/
theorem solid_join (hd : 1 ≤ d) (hF : EucCont F) {x y : Space d} {Λ δ η lo hi lo' hi' S : ℝ} (hM' : Many F Λ δ⁻¹ lo' hi' S) (hM : Many F Λ δ⁻¹ lo hi S) (hΛ : 1 ≤ Λ) (hlo : 0 < lo) (hhi : 0 < hi) (hS : 0 < S)
    (hh : 6 * hi ≤ lo') (hδ' : 6 * hi' ≤ δ) (hη : 3 * hi' ≤ η) (hlh : lo' ≤ hi') (hδ1 : δ ≤ 1) {N M : ℕ} (hN : 2 ≤ N * lo) {n : ℕ} (hn : n ≤ M) (hxy : Ch U δ x n y) (hx : Ch U δ x 0 x) :
    intSetDist F U (cbox x η) (cbox y η) ≤ ENNReal.ofReal (fac Λ ^ (N * (M + 1)) * (2 * Λ) * S) := by
  have hlo' : 0 < lo' := by linarith
  have hhi' : 0 < hi' := by linarith
  obtain ⟨z, r, s, hxz, h1, h2, hs, hz⟩ := hM' x (hx.2 (self_mem_cbox x (by linarith))).2
  have hr : 0 < r := by linarith
  obtain ⟨Q, l, hQ, hQU, hQ0, hQl, hQL⟩ := hz.curve hΛ hS hs (inner_mem hd) (outer_mem hd)
  have hb : buf z r ⊆ cbox x (3 * hi') := fun w hw i => by
    have h3 := abs_lt.1 (hw.1 i); have h4 := abs_le.1 (hxz i)
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hbU : buf z r ⊆ U := fun w hw => (hx.2 (cbox_le (hb hw) (by linarith))).1
  have h0l := left_mem_Icc.2 hQ.1
  have hll := right_mem_Icc.2 hQ.1
  have hfar : ∀ q, Q 0 ∉ obox q (3 * hi) ∨ Q l ∉ obox q (3 * hi) := fun q => by
    by_contra! hcon
    have h3 := abs_lt.1 (hcon.1 ⟨0, hd⟩); have h4 := abs_lt.1 (hcon.2 ⟨0, hd⟩)
    have h5 := abs_le.1 (hQ0 ⟨0, hd⟩); have h6 := abs_le.1 (hQl ⟨0, hd⟩)
    rw [coord] at h5 h6
    simp only [cst] at h5 h6
    linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
  have hinv : Inv F U (Q 0) (Q l) (Q 0) (2 * Λ * S) :=
    ⟨by rw [intDist_self F (hbU (hQU h0l))]; exact zero_le, (intDist_le_len_sub hQ (hQU.mono_right hbU) hll h0l).trans hQL⟩
  have hSL : S ≤ 2 * Λ * S := by nlinarith
  obtain ⟨q, h3, h4⟩ := iterate hd hF (p := x) (t := 3 * hi') hM hΛ hlo hhi hS hSL hfar (by linarith) (hb (hQU h0l)) (fun w hw => hx.2 (cbox_le hw (by linarith))) hinv N
  have hNl : 3 * hi' - N * lo ≤ 3 * hi := by linarith
  have hSL' : S ≤ fac Λ ^ N * (2 * Λ * S) := hSL.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_fac hΛ)))
  obtain ⟨q', h5, h6⟩ := along hd hF hM hΛ hlo hhi hS hSL' hfar (by linarith) hδ1 hN (cbox_le h3 (max_le le_rfl hNl)) h4 hxy
  refine (iInf₂_le (Q 0) (cbox_le (hb (hQU h0l)) hη)).trans ((iInf₂_le q' (cbox_le h5 (by linarith))).trans (h6.1.trans (ENNReal.ofReal_le_ofReal ?_)))
  rw [← mul_assoc, ← pow_add, mul_assoc (fac Λ ^ _) (2 * Λ) S]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_fac hΛ) ?_) (by positivity)
  calc N * n + N = N * (n + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end AlmostSureLFPP.Sol
