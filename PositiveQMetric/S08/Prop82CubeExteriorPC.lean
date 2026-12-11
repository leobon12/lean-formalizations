import PositiveQMetric.S08.Prop82CubeExteriorGeom

/-!
# P2b-Corner: the clipped cube exterior is path-connected (`S08CubeExtPathConnected d`, `d ≥ 3`)

The open region `s08Band r R ∩ s08OrthantOpen clipped sg κ ∩ (cbox z' ρ)ᶜ` with no two opposite faces of the
cube inside the band's box (`S08CubeFaceConfig R z' ρ`) is path-connected when nonempty, in every dimension
`d ≥ 3`.

Route. Inside the box `|x_k| < R`, a coordinate is outside the cube's interval exactly on one side (the
other face is outside the box), so the points of the region whose `i`-th coordinate is outside the cube's
interval form `Πᵢ ∖ cbox 0 r`, where `Πᵢ` is a product of intervals (`Πᵢ` convex). A product of intervals
minus a centred cube is path-connected as soon as two different coordinates `k₁ ≠ k₂` can be set to values
beyond `r` (`s08_joinedIn_minus_cube`): every point is joined to a hub by segments along which one coordinate
beyond `r` is frozen. Two pieces `i ≠ i'` meet at a point with a third coordinate beyond `r` (`d ≥ 3`).
-/

noncomputable section
open Set
open HigherDimLFPP.DGZ (cbox obox)

namespace PositiveQMetric

variable {d : ℕ}

/-- Replace the `k`-th coordinate of `x` by `t`. -/
def s08SetCoord (x : Space d) (k : Fin d) (t : ℝ) : Space d :=
  WithLp.toLp 2 (Function.update (fun j => x j) k t)

@[simp] theorem s08SetCoord_same (x : Space d) (k : Fin d) (t : ℝ) : s08SetCoord x k t k = t := by
  simp [s08SetCoord]

theorem s08SetCoord_ne (x : Space d) {k j : Fin d} (h : j ≠ k) (t : ℝ) :
    s08SetCoord x k t j = x j := by
  simp [s08SetCoord, Function.update_of_ne h]

/-- In dimension `d ≥ 3`, a coordinate different from two given ones. -/
theorem exists_fin_ne_ne (hd : 3 ≤ d) (i j : Fin d) : ∃ k : Fin d, k ≠ i ∧ k ≠ j := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases h0 : (i : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 0
  · refine ⟨⟨0, by omega⟩, fun h => h0.1 ?_, fun h => h0.2 ?_⟩ <;> rw [← h]
  by_cases h1 : (i : ℕ) ≠ 1 ∧ (j : ℕ) ≠ 1
  · refine ⟨⟨1, by omega⟩, fun h => h1.1 ?_, fun h => h1.2 ?_⟩ <;> rw [← h]
  simp only [not_and_or, not_not, ne_eq] at h0 h1
  refine ⟨⟨2, by omega⟩, fun h => ?_, fun h => ?_⟩
  · have := congrArg Fin.val h; simp only at this; omega
  · have := congrArg Fin.val h; simp only at this; omega

/-- A set of points whose coordinates lie in convex sets is convex. -/
theorem convex_coordwise {I : Fin d → Set ℝ} (hI : ∀ k, Convex ℝ (I k)) :
    Convex ℝ {x : Space d | ∀ k, x k ∈ I k} := by
  intro x hx y hy a b ha hb hab k
  have := hI k (hx k) (hy k) ha hb hab
  simpa using this

/-- Two points of a convex set sharing one coordinate beyond `r` are joined, along their segment,
in the part of the set outside the centred cube `cbox 0 r`. -/
theorem s08_joinedIn_common_coord {K : Set (Space d)} (hK : Convex ℝ K) {r : ℝ} {x y : Space d}
    (hx : x ∈ K) (hy : y ∈ K) {k : Fin d} (hxy : x k = y k) (hr : r < |x k|) :
    JoinedIn {z ∈ K | ∃ k, r < |z k|} x y := by
  apply JoinedIn.of_segment_subset
  intro z hz
  refine ⟨hK.segment_subset hx hy hz, k, ?_⟩
  obtain ⟨a, b, -, -, hab, rfl⟩ := hz
  have : (a • x + b • y) k = x k := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← hxy]
    rw [← add_mul, hab, one_mul]
  rw [this]; exact hr

/-- **A convex set minus a centred cube is path-connected** as soon as two different coordinates can be
reset to values beyond `r` inside the set. -/
theorem s08_joinedIn_minus_cube {K : Set (Space d)} (hK : Convex ℝ K) {r : ℝ}
    {k₁ k₂ : Fin d} (hk : k₁ ≠ k₂) {t₁ t₂ : ℝ} (ht₁ : r < |t₁|) (ht₂ : r < |t₂|)
    (hc₁ : ∀ x ∈ K, s08SetCoord x k₁ t₁ ∈ K) (hc₂ : ∀ x ∈ K, s08SetCoord x k₂ t₂ ∈ K) :
    ∀ x ∈ {z ∈ K | ∃ k, r < |z k|}, ∀ y ∈ {z ∈ K | ∃ k, r < |z k|},
      JoinedIn {z ∈ K | ∃ k, r < |z k|} x y := by
  let hub : Space d → Space d := fun x => s08SetCoord (s08SetCoord x k₁ t₁) k₂ t₂
  have hhubK : ∀ x ∈ K, hub x ∈ K := fun x hx => hc₂ _ (hc₁ x hx)
  have hhub2 : ∀ x, hub x k₂ = t₂ := fun x => s08SetCoord_same _ _ _
  have hto : ∀ x ∈ {z ∈ K | ∃ k, r < |z k|}, JoinedIn {z ∈ K | ∃ k, r < |z k|} x (hub x) := by
    rintro x ⟨hxK, k, hk'⟩
    by_cases hkk : k = k₁
    · rw [hkk] at hk'
      have hx2 := hc₂ x hxK
      refine (s08_joinedIn_common_coord hK hxK hx2 (k := k₁) (s08SetCoord_ne x hk t₂).symm
        hk').trans ?_
      refine s08_joinedIn_common_coord hK hx2 (hhubK x hxK) (k := k₂) ?_ ?_
      · rw [s08SetCoord_same, hhub2]
      · rw [s08SetCoord_same]; exact ht₂
    · have hx1 := hc₁ x hxK
      refine (s08_joinedIn_common_coord hK hxK hx1 (k := k) (s08SetCoord_ne x hkk t₁).symm
        hk').trans ?_
      refine s08_joinedIn_common_coord hK hx1 (hc₂ _ hx1) (k := k₁) ?_ ?_
      · rw [s08SetCoord_ne _ hk]
      · rw [s08SetCoord_same]; exact ht₁
  intro x hx y hy
  refine (hto x hx).trans (JoinedIn.trans ?_ (hto y hy).symm)
  refine s08_joinedIn_common_coord hK (hhubK x hx.1) (hhubK y hy.1) (k := k₂) ?_ ?_
  · rw [hhub2, hhub2]
  · rw [hhub2]; exact ht₂

/-- **`S08CubeExtPathConnected d` holds in every dimension `d ≥ 3`.** -/
theorem s08CubeExtPathConnected_holds (hd : 3 ≤ d) : S08CubeExtPathConnected d := by
  intro r R κ clipped sg z' ρ hr hrR hκ hsg hcfg hne
  -- the coordinate sets of the piece `i` (coordinate `i` outside the cube's interval)
  let J : Fin d → Fin d → Set ℝ := fun i k =>
    {t | |t| < R ∧ (k ∈ clipped → -κ < (sg k : ℝ) * t) ∧ (k = i → ρ < |t - z' k|)}
  have hJ : ∀ i k, Convex ℝ (J i k) := by
    intro i k
    refine Set.OrdConnected.convex ⟨fun a ha b hb s hs => ?_⟩
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    obtain ⟨hs1, hs2⟩ := hs
    rw [abs_lt] at ha1 hb1
    refine ⟨?_, fun hk => ?_, fun hk => ?_⟩
    · rw [abs_lt]; constructor <;> linarith
    · have h2a := ha2 hk
      have h2b := hb2 hk
      rcases hsg k hk with h | h
      · rw [h] at h2a h2b ⊢; push_cast at h2a h2b ⊢; linarith
      · rw [h] at h2a h2b ⊢; push_cast at h2a h2b ⊢; linarith
    · have ha3' := ha3 hk
      have hb3' := hb3 hk
      rcases hcfg k with hc | hc
      · have : ρ < a - z' k := by
          rcases lt_abs.mp ha3' with h | h
          · exact h
          · linarith
        rw [lt_abs]; left; linarith
      · have : ρ < z' k - b := by
          rcases lt_abs.mp hb3' with h | h
          · linarith
          · linarith
        rw [lt_abs]; right; linarith
  have hJmono : ∀ i i' k t, k ≠ i' → t ∈ J i k → t ∈ J i' k :=
    fun i i' k t hk ht => ⟨ht.1, ht.2.1, fun h => absurd h hk⟩
  let Pi : Fin d → Set (Space d) := fun i => {x | ∀ k, x k ∈ J i k}
  have hPi : ∀ i, Convex ℝ (Pi i) := fun i => convex_coordwise (hJ i)
  let S : Fin d → Set (Space d) := fun i => {z ∈ Pi i | ∃ k, r < |z k|}
  have hupd : ∀ i (x : Space d) k t, (∀ j, j ≠ k → x j ∈ J i j) → t ∈ J i k →
      s08SetCoord x k t ∈ Pi i := by
    intro i x k t hx ht j
    by_cases hj : j = k
    · rw [hj, s08SetCoord_same]; exact ht
    · rw [s08SetCoord_ne _ hj]; exact hx j hj
  -- the values beyond `r` used to reset coordinates
  set m : ℝ := (r + R) / 2 with hm
  let tv : Fin d → ℝ := fun k => if k ∈ clipped then (sg k : ℝ) * m else m
  have htv_abs : ∀ k, |tv k| = m := by
    intro k
    simp only [tv]
    split_ifs with hk
    · rcases hsg k hk with h | h <;> rw [h] <;> push_cast <;>
        simp [abs_of_pos (show (0 : ℝ) < m by rw [hm]; linarith)]
    · exact abs_of_pos (by rw [hm]; linarith)
  have htv_r : ∀ k, r < |tv k| := fun k => by rw [htv_abs]; rw [hm]; linarith
  have htv_J : ∀ i k, k ≠ i → tv k ∈ J i k := by
    intro i k hki
    refine ⟨by rw [htv_abs, hm]; linarith, fun hk => ?_, fun h => absurd h hki⟩
    simp only [tv, hk, if_true]
    rcases hsg k hk with h | h <;> rw [h] <;> push_cast <;> nlinarith
  -- each piece is path-connected
  have hS : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, JoinedIn (S i) x y := by
    intro i
    obtain ⟨k₁, hk₁, -⟩ := exists_fin_ne_ne hd i i
    obtain ⟨k₂, hk₂, hk₁₂⟩ := exists_fin_ne_ne hd i k₁
    exact s08_joinedIn_minus_cube (hPi i) (Ne.symm hk₁₂) (htv_r k₁) (htv_r k₂)
      (fun x hx => hupd i x k₁ _ (fun j _ => hx j) (htv_J i k₁ hk₁))
      (fun x hx => hupd i x k₂ _ (fun j _ => hx j) (htv_J i k₂ hk₂))
  -- the pieces cover the region
  have hSV : ∀ i, S i ⊆ s08Band r R ∩ s08OrthantOpen clipped sg κ ∩ (cbox z' ρ)ᶜ := by
    intro i x hx
    refine ⟨⟨⟨fun k => (hx.1 k).1, hx.2⟩, fun k hk => (hx.1 k).2.1 hk⟩, fun hc => ?_⟩
    have h1 := (hx.1 i).2.2 rfl
    have h2 := hc i
    linarith
  have hVS : ∀ x ∈ s08Band r R ∩ s08OrthantOpen clipped sg κ ∩ (cbox z' ρ)ᶜ, ∃ i, x ∈ S i := by
    rintro x ⟨⟨⟨hxR, k, hk⟩, hxO⟩, hxc⟩
    have : ∃ i, ρ < |x i - z' i| := by
      by_contra h
      push_neg at h
      exact hxc h
    obtain ⟨i, hi⟩ := this
    refine ⟨i, fun j => ⟨hxR j, fun hj => hxO j hj, fun hji => ?_⟩, k, hk⟩
    rw [hji]; exact hi
  refine isPathConnected_iff.mpr ⟨hne, fun x hx y hy => ?_⟩
  obtain ⟨i, hxi⟩ := hVS x hx
  obtain ⟨i', hyi⟩ := hVS y hy
  by_cases hii : i = i'
  · rw [← hii] at hyi
    exact (hS i x hxi y hyi).mono (hSV i)
  · obtain ⟨k₃, hk₃i, hk₃i'⟩ := exists_fin_ne_ne hd i i'
    let w₀ := s08SetCoord x i' (y i')
    let w := s08SetCoord w₀ k₃ (tv k₃)
    have hw₀i : w₀ ∈ Pi i := hupd i x i' (y i') (fun j _ => hxi.1 j)
      (hJmono i' i i' (y i') (Ne.symm hii) (hyi.1 i'))
    have hw₀i' : w₀ ∈ Pi i' := hupd i' x i' (y i')
      (fun j hj => hJmono i i' j (x j) hj (hxi.1 j)) (hyi.1 i')
    have hwr : ∃ k, r < |w k| := ⟨k₃, by simp only [w, s08SetCoord_same]; exact htv_r k₃⟩
    have hwi : w ∈ S i :=
      ⟨hupd i w₀ k₃ _ (fun j _ => hw₀i j) (htv_J i k₃ hk₃i), hwr⟩
    have hwi' : w ∈ S i' :=
      ⟨hupd i' w₀ k₃ _ (fun j _ => hw₀i' j) (htv_J i' k₃ hk₃i'), hwr⟩
    exact ((hS i x hxi w hwi).mono (hSV i)).trans ((hS i' w hwi' y hyi).mono (hSV i'))

end PositiveQMetric

#print axioms PositiveQMetric.s08_joinedIn_minus_cube
#print axioms PositiveQMetric.s08CubeExtPathConnected_holds
