import ConformalDimension.Hull.Hulls
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Bands, good bands and the events `F_*`, `F̃` (blueprint A §A2.2–A2.3; packet PA-1)

* `band D w t u = A(w, t, u) = {t < e_w < t + 8u}` and the arrival coordinate `arrival D w t = e_w − t`;
  **Lemma 2.2′** (`abs_arrival_sub_le`, `arrival_eq_zero_of_mem_hullSphere`, `arrival_eq_of_mem_hullSphere`,
  `ballD_subset_band`, `mem_band_of_len_lt`, `internal_band_eq`).
* `IsGoodBand D w t u :⇔ ∀ z, t + 2u ≤ e_w(z) ≤ t + 6u → e_z(w) ≥ u`; **Lemma 2.3′** (`isGoodBand_of_lt_dDiam`):
  `diam_D Σ_{t+8u}(w) > 18u ⇒ Good(w, t, u)`.
* Scales `rScale α R₀ j = R₀ α^j`, `uScale α ζ R₀ j = R₀ α^{j−1+ζ}` (`uScale_eq : u_j = α^ζ r_{j−1}`);
  `bigSphereRadii D x c = {v : diam_D Σ_v(x) > c}`; `FStar D α ζ R₀ j x` ((2.1)) and `FTilde D α ζ R₀ j x`;
  **(2.2)** (`fTilde_of_fStar`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

namespace ConformalDimension.Hull

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Bands and the arrival coordinate (Lemma 2.2′) -/

/-- The band `A(w, t, u) = {t < e_w < t + 8u} = H°_{t+8u}(w) ∖ H•_t(w)`. -/
def band (D : ContMetric d) (w : Rd d) (t u : ℝ) : Set (Rd d) :=
  {z | t < escLevel D (cocompact (Rd d)) w z ∧ escLevel D (cocompact (Rd d)) w z < t + 8 * u}

/-- The arrival coordinate `T = e_w − t` (globally defined). -/
def arrival (D : ContMetric d) (w : Rd d) (t : ℝ) (z : Rd d) : ℝ :=
  escLevel D (cocompact (Rd d)) w z - t

variable {D : ContMetric d}

theorem band_eq (w : Rd d) (t u : ℝ) : band D w t u = hullOpen D w (t + 8 * u) \ hullClosed D w t := by
  ext z
  simp [band, not_le, and_comm]

/-- **Lemma 2.2′ (i)**: the arrival coordinate is `1`-Lipschitz for `D` on all of `E`. -/
theorem abs_arrival_sub_le (hL : D.IsLength) [ProperSpace D.Space] (w : Rd d) (t : ℝ) (z z' : Rd d) :
    |arrival D w t z - arrival D w t z'| ≤ D.1 (z, z') := by
  simp only [arrival, sub_sub_sub_cancel_right]
  exact abs_escLevel_sub_le hL _ w z z'

/-- **Lemma 2.2′ (ii)**: `T = 0` on `Σ_t(w)`. -/
theorem arrival_eq_zero_of_mem_hullSphere {w z : Rd d} {t : ℝ} (hz : z ∈ hullSphere D w t) :
    arrival D w t z = 0 := by
  simp [arrival, hz.1]

/-- **Lemma 2.2′ (ii)**: `T = 8u` on `Σ_{t+8u}(w)`. -/
theorem arrival_eq_of_mem_hullSphere {w z : Rd d} {t u : ℝ} (hz : z ∈ hullSphere D w (t + 8 * u)) :
    arrival D w t z = 8 * u := by
  simp [arrival, hz.1]

/-- **Lemma 2.2′ (iii)**: if `T(z) ∈ [2u, 6u]` then `B_u(z) ⊆ A(w, t, u)`. -/
theorem ballD_subset_band (hL : D.IsLength) [ProperSpace D.Space] {w z : Rd d} {t u : ℝ}
    (h2 : 2 * u ≤ arrival D w t z) (h6 : arrival D w t z ≤ 6 * u) : {z' | D.1 (z, z') < u} ⊆ band D w t u := by
  intro z' hz'
  have hz'' : D.1 (z, z') < u := hz'
  have h := abs_arrival_sub_le hL w t z' z
  rw [D.apply_comm] at h
  have h' := abs_lt.1 (h.trans_lt hz'')
  simp only [arrival] at h2 h6 h'
  exact ⟨by linarith [h'.1], by linarith [h'.2]⟩

/-- **Lemma 2.2′ (iii)**: a curve of `D`-length `< u` starting at `z` with `T(z) ∈ [2u, 6u]` stays in the band. -/
theorem mem_band_of_len_lt (hL : D.IsLength) [ProperSpace D.Space] {w : Rd d} {t u : ℝ} {π : ℝ → Rd d}
    {a b : ℝ} (h2 : 2 * u ≤ arrival D w t (π a)) (h6 : arrival D w t (π a) ≤ 6 * u)
    (hlen : D.len π a b < ENNReal.ofReal u) : ∀ s ∈ Icc a b, π s ∈ band D w t u := by
  intro s hs
  refine ballD_subset_band hL h2 h6 ?_
  have h1 : ENNReal.ofReal (D.1 (π a, π s)) < ENNReal.ofReal u :=
    lt_of_le_of_lt ((D.ofReal_le_len π hs.1).trans (D.len_mono π le_rfl hs.2)) hlen
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (D.nonneg _ _)).1 h1

/-- **Lemma 2.2′ (iii)**: internal and ambient distances from `z` agree on `B_u(z)` when `T(z) ∈ [2u, 6u]`. -/
theorem internal_band_eq (hL : D.IsLength) [ProperSpace D.Space] {w z z' : Rd d} {t u : ℝ}
    (h2 : 2 * u ≤ arrival D w t z) (h6 : arrival D w t z ≤ 6 * u) (hz' : D.1 (z, z') < u) :
    D.internal (band D w t u) z z' = ENNReal.ofReal (D.1 (z, z')) := by
  refine le_antisymm ?_ (D.ofReal_le_internal _ z z')
  obtain ⟨P, hP0, hP1, hPd, -, hlen⟩ := exists_geodesicMap D hL z z'
  set L := D.1 (z, z') with hLdef
  have hL0 : 0 ≤ L := D.nonneg z z'
  have hmaps : MapsTo P (Icc 0 L) (band D w t u) := by
    intro s hs
    refine ballD_subset_band hL h2 h6 ?_
    show D.1 (z, P s) < u
    rw [← hP0, hPd 0 ⟨le_rfl, hL0⟩ s hs, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 hz'
  have h := D.internal_le_len hL0 P.continuous.continuousOn hmaps
  rwa [hP0, hP1, hlen] at h

/-! ### Good bands (Lemma 2.3′) -/

/-- `Good(w, t, u)`: every `z` with `t + 2u ≤ e_w(z) ≤ t + 6u` has `e_z(w) ≥ u`. -/
def IsGoodBand (D : ContMetric d) (w : Rd d) (t u : ℝ) : Prop :=
  ∀ z, t + 2 * u ≤ escLevel D (cocompact (Rd d)) w z → escLevel D (cocompact (Rd d)) w z ≤ t + 6 * u →
    u ≤ escLevel D (cocompact (Rd d)) z w

/-- The key step of Lemma 2.3′: if `t + 2u ≤ e_w(z) ≤ t + 6u` and `e_z(w) < u`, every `o ∈ Σ_{t+8u}(w)` is within
`8u` of a point of `B_u(z)`. -/
theorem exists_near_of_not_good (hL : D.IsLength) [ProperSpace D.Space] {w z o : Rd d} {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 < u) (h2 : t + 2 * u ≤ escLevel D (cocompact (Rd d)) w z)
    (h6 : escLevel D (cocompact (Rd d)) w z ≤ t + 6 * u) (hzw : escLevel D (cocompact (Rd d)) z w < u)
    (ho : o ∈ hullSphere D w (t + 8 * u)) : ∃ m, D.1 (m, z) < u ∧ D.1 (m, o) ≤ 8 * u := by
  set e := escLevel D (cocompact (Rd d)) with he
  obtain ⟨P, hP0, hP1, hPd, -, -⟩ := exists_geodesicMap D hL w o
  set L := D.1 (w, o) with hLdef
  have hLeq : L = t + 8 * u := ho.2
  have hL0 : 0 ≤ L := D.nonneg w o
  have hdw : ∀ s ∈ Icc 0 L, D.1 (w, P s) = s := fun s hs => by
    rw [← hP0, hPd 0 ⟨le_rfl, hL0⟩ s hs, sub_zero, abs_of_nonneg hs.1]
  have hdo : ∀ s ∈ Icc 0 L, D.1 (P s, o) = L - s := fun s hs => by
    rw [← hP1, hPd s hs L ⟨hL0, le_rfl⟩, abs_of_nonneg (by linarith [hs.2])]
  by_contra hne
  push Not at hne
  have hfar : ∀ s ∈ Icc t L, u ≤ D.1 (P s, z) := fun s hs => by
    by_contra hlt
    push Not at hlt
    have h8 := hne (P s) hlt
    rw [hdo s ⟨ht.trans hs.1, hs.2⟩] at h8
    linarith [hs.1]
  set u' := (e z w + u) / 2 with hu'
  have hu'u : u' < u := by rw [hu']; linarith
  have hu'e : e z w < u' := by rw [hu']; linarith
  have hu'0 : 0 ≤ u' := by have := escLevel_nonneg D (cocompact (Rd d)) z w; linarith
  set K := {k | D.1 (z, k) ≤ u'} with hKdef
  -- levels of `e_w` on `K`
  have hK : ∀ k ∈ K, t + u < e w k ∧ e w k ≤ t + 6 * u + u' := fun k hk => by
    have h := abs_escLevel_sub_le hL (cocompact (Rd d)) w k z
    rw [D.apply_comm] at h
    have h' := abs_le.1 (h.trans hk)
    exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  -- the geodesic avoids `K`
  have hPK : ∀ s ∈ Icc 0 L, u' < D.1 (z, P s) := fun s hs => by
    rcases le_or_gt s t with hst | hts
    · by_contra hle
      push Not at hle
      have h1 := (hK (P s) hle).1
      have h2' := escLevel_le_metric D (cocompact (Rd d)) w (P s)
      rw [hdw s hs] at h2'
      linarith
    · rw [D.apply_comm]; exact hu'u.trans_le (hfar s ⟨hts.le, hs.2⟩)
  -- an escape path from `o` avoiding `K`
  have heo : e w o = t + 8 * u := ho.1
  obtain ⟨γ, hγ, hav⟩ := exists_escPath_avoiding (D := D) (F := cocompact (Rd d)) (y := w) (q := o) (K := K)
    (c := t + 6 * u + u') (by linarith) (fun k hk => (hK k hk).2) (by
      show t + 6 * u + u' < e w o
      rw [heo]; linarith)
  have hlev : u' ≤ e z o := by
    refine le_trans ?_ (lev_le_escLevel D hγ)
    refine le_lev D fun s hs => ?_
    have := hav s hs
    simp only [hKdef, mem_ofPred_eq, not_le] at this
    exact this.le
  have hcat := min_le_escLevel_of_path D (cocompact (Rd d)) z P hL0 (m := u') fun s hs => (hPK s hs).le
  rw [hP0, hP1, min_eq_left hlev] at hcat
  linarith

/-- **Lemma 2.3′**: for `t ≥ 0`, `u > 0`, if `diam_D Σ_{t+8u}(w) > 18u` then `Good(w, t, u)`. -/
theorem isGoodBand_of_lt_dDiam (hL : D.IsLength) [ProperSpace D.Space] {w : Rd d} {t u : ℝ} (ht : 0 ≤ t)
    (hu : 0 < u) (hdiam : 18 * u < dDiam D (hullSphere D w (t + 8 * u))) : IsGoodBand D w t u := by
  intro z h2 h6
  by_contra hlt
  push Not at hlt
  refine absurd hdiam (not_lt.2 (dDiam_le D (by linarith) fun o₁ ho₁ o₂ ho₂ => ?_))
  obtain ⟨m₁, hm₁z, hm₁o⟩ := exists_near_of_not_good hL ht hu h2 h6 hlt ho₁
  obtain ⟨m₂, hm₂z, hm₂o⟩ := exists_near_of_not_good hL ht hu h2 h6 hlt ho₂
  have t1 := D.apply_triangle o₁ m₁ o₂
  have t2 := D.apply_triangle m₁ z o₂
  have t3 := D.apply_triangle z m₂ o₂
  rw [D.apply_comm o₁ m₁] at t1
  rw [D.apply_comm z m₂] at t3
  linarith

/-! ### Scales and the events `F_*`, `F̃` -/

/-- `r_j = R₀ α^j`. -/
def rScale (α R₀ : ℝ) (j : ℤ) : ℝ := R₀ * α ^ (j : ℝ)

/-- `u_j = R₀ α^{j−1+ζ}`. -/
def uScale (α ζ R₀ : ℝ) (j : ℤ) : ℝ := R₀ * α ^ ((j : ℝ) - 1 + ζ)

theorem rScale_pos {α R₀ : ℝ} (hα : 0 < α) (hR₀ : 0 < R₀) (j : ℤ) : 0 < rScale α R₀ j :=
  mul_pos hR₀ (Real.rpow_pos_of_pos hα _)

theorem uScale_pos {α ζ R₀ : ℝ} (hα : 0 < α) (hR₀ : 0 < R₀) (j : ℤ) : 0 < uScale α ζ R₀ j :=
  mul_pos hR₀ (Real.rpow_pos_of_pos hα _)

/-- `u_j = α^ζ r_{j−1}`. -/
theorem uScale_eq {α ζ R₀ : ℝ} (hα : 0 < α) (j : ℤ) : uScale α ζ R₀ j = α ^ ζ * rScale α R₀ (j - 1) := by
  simp only [uScale, rScale, Int.cast_sub, Int.cast_one]
  rw [Real.rpow_add hα]
  ring

/-- `r_j = α r_{j−1}`. -/
theorem rScale_eq {α R₀ : ℝ} (hα : 0 < α) (j : ℤ) : rScale α R₀ j = α * rScale α R₀ (j - 1) := by
  simp only [rScale, Int.cast_sub, Int.cast_one]
  rw [show (j : ℝ) = ((j : ℝ) - 1) + 1 by ring, Real.rpow_add hα, Real.rpow_one]
  ring_nf

/-- The radii with a large hull sphere: `{v : diam_D Σ_v(x) > c}`. -/
def bigSphereRadii (D : ContMetric d) (x : Rd d) (c : ℝ) : Set ℝ :=
  {v | c < dDiam D (hullSphere D x v)}

/-- **(2.1)** `F_*(x, j)`: `Leb{v ∈ [3R/16, R/4] : diam_D Σ_v(x) > 32u} > 0`, with `R = r_{j−1} = R₀ α^{j−1}` and
`u = u_j = R₀ α^{j−1+ζ}`. -/
def FStar (D : ContMetric d) (α ζ R₀ : ℝ) (j : ℤ) (x : Rd d) : Prop :=
  0 < volume (Icc (3 * rScale α R₀ (j - 1) / 16) (rScale α R₀ (j - 1) / 4) ∩
    bigSphereRadii D x (32 * uScale α ζ R₀ j))

/-- `F̃(x, j)`: `∃ w, ∃ t ≥ 0, Good(w, t, u) ∧ H°_{R/16}(x) ⊆ H•_t(w) ∧ H°_{t+8u}(w) ⊆ H°_{5R/16}(x)`, with
`R = r_{j−1}`, `u = u_j`. -/
def FTilde (D : ContMetric d) (α ζ R₀ : ℝ) (j : ℤ) (x : Rd d) : Prop :=
  ∃ w : Rd d, ∃ t : ℝ, 0 ≤ t ∧ IsGoodBand D w t (uScale α ζ R₀ j) ∧
    hullOpen D x (rScale α R₀ (j - 1) / 16) ⊆ hullClosed D w t ∧
    hullOpen D w (t + 8 * uScale α ζ R₀ j) ⊆ hullOpen D x (5 * rScale α R₀ (j - 1) / 16)

/-- **(2.2)**: if `u_j ≤ r_{j−1}/128` (i.e. `α^ζ ≤ 2^{−7}`), then `F_*(x, j)` and `D(x, y) ≤ r_{j−1}/16` imply
`F̃(y, j)`. -/
theorem fTilde_of_fStar (hL : D.IsLength) [ProperSpace D.Space] {α ζ R₀ : ℝ} (hα : 0 < α) (hR₀ : 0 < R₀)
    (hC1 : α ^ ζ ≤ 1 / 128) {j : ℤ} {x y : Rd d} (hF : FStar D α ζ R₀ j x)
    (hxy : D.1 (x, y) ≤ rScale α R₀ (j - 1) / 16) : FTilde D α ζ R₀ j y := by
  set R := rScale α R₀ (j - 1) with hRdef
  set u := uScale α ζ R₀ j with hudef
  have hR : 0 < R := rScale_pos hα hR₀ _
  have hu : 0 < u := uScale_pos hα hR₀ _
  have huR : u ≤ R / 128 := by
    rw [hudef, uScale_eq hα, ← hRdef]
    nlinarith
  obtain ⟨v, hvI, hvd⟩ := nonempty_of_measure_ne_zero hF.ne'
  set t := v - 8 * u with htdef
  have htv : t + 8 * u = v := by rw [htdef]; ring
  have ht : R / 8 ≤ t := by rw [htdef]; linarith [hvI.1]
  have ht0 : 0 ≤ t := le_trans (by linarith) ht
  refine ⟨x, t, ht0, ?_, ?_, ?_⟩
  · refine isGoodBand_of_lt_dDiam hL ht0 hu ?_
    rw [htv]
    have : 32 * u < dDiam D (hullSphere D x v) := hvd
    linarith
  · refine (hullOpen_subset_hullOpen_center (ρ' := R / 8) ?_).trans
      ((hullOpen_subset_hullClosed x _).trans (hullClosed_mono ht))
    rw [D.apply_comm]; linarith
  · rw [htv]
    refine hullOpen_subset_hullOpen_center ?_
    linarith [hvI.2]

end ConformalDimension.Hull
