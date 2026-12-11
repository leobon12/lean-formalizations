import PositiveQMetric.S20.B2_MarkedTree
import PositiveQMetric.S20.B2_Replacements
import PositiveQMetric.S20.B2_Splice

/-!
# Protected marks along the spine (SV-20.10, second paragraph)

Paper p. 92, text lines 4835–4844: "Subdivide all edges ... sufficiently often that every edge
has length `< δ/10`. Pick an interior point of each edge and finitely many pairwise disjoint
replacement neighbourhoods avoiding the other edges and all vertices. SV-20.9 gives a detour
in each of cost `< δ/10`, with contacts strictly inside that edge and interior avoiding the old
edge. Replace that subarc."

`S20Caterpillar.exists_marked`: a caterpillar whose spine is geodesic-dense (every
nondegenerate spine interval contains a finite canonical geodesic piece), on a sample where the
conclusion of SV-20.9 holds (`S20SmallReplacements`), becomes a marked caterpillar with gap `g`
whose carrier stays in any prescribed open neighbourhood of the old one; pendants, attachment
times and any prescribed finite set of spine points are kept. The spine is cut into `n` pieces
of length `< g/4`; in each piece a window inside a geodesic piece, away from the attachment
times and the kept points, receives a replacement of cost `< g/4` inside a ball that misses the
rest of the tree and the other balls. A spine interval containing no full middle lies in two
consecutive pieces, of total new length `< g`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- An open interval minus a finite set contains a nondegenerate closed interval. -/
theorem s20_exists_Icc_avoid {a b : ℝ} (hab : a < b) (F : Finset ℝ) :
    ∃ a' b', a < a' ∧ a' < b' ∧ b' < b ∧ ∀ x ∈ Icc a' b', x ∉ F := by
  obtain ⟨y, hy, hyF⟩ := (Set.Ioo_infinite hab).exists_notMem_finset F
  have hFc : IsClosed (F : Set ℝ) := F.finite_toSet.isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hFc.isOpen_compl y hyF
  set ρ := min (r / 2) (min ((y - a) / 2) ((b - y) / 2)) with hρdef
  have h1 : ρ ≤ r / 2 := min_le_left _ _
  have h2 : ρ ≤ (y - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ρ ≤ (b - y) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hρ : 0 < ρ := lt_min (half_pos hr) (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
  refine ⟨y - ρ, y + ρ, by linarith [hy.1], by linarith, by linarith [hy.2],
    fun x hx hxF => hball ?_ hxF⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1, hx.2]

namespace S20Caterpillar

variable {d : ℕ} {E D : ExtMetric (Space d)} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A short spine needs no marks. -/
theorem exists_marked_of_L_zero (C : S20Caterpillar E ι) {c₀ g : ℝ} (hg : 0 < g)
    (hshort : ∀ j, C.μ j (C.ℓ j) < g) (hL0 : C.L = 0) :
    ∃ M : S20MarkedCaterpillar E D ι (Fin 0) c₀ g, M.toS20Caterpillar = C :=
  ⟨{ C with
      s := Fin.elim0, t := Fin.elim0, a := Fin.elim0
      hs := fun m => m.elim0, hst := fun m => m.elim0, ht := fun m => m.elim0
      hτm := fun _ m => m.elim0, hmark_len := fun m => m.elim0
      hmark_low := fun m => m.elim0, ha := fun m => m.elim0, hg := hg
      hgap := by
        intro b₁ b₂ hb₁ hb₁₂ hb₂ _
        have e1 : b₁ = 0 := le_antisymm (hb₁₂.trans (hb₂.trans hL0.le)) hb₁
        have e2 : b₂ = 0 := le_antisymm (hb₂.trans hL0.le) (hb₁.trans hb₁₂)
        rw [e1, e2, sub_self]
        exact hg
      hshort := hshort }, rfl⟩

/-- **SV-20.10, marks.** Geodesic-dense spine + SV-20.9's conclusion ⇒ marked caterpillar. -/
theorem exists_marked (C : S20Caterpillar E ι) {c₀ g : ℝ} (hg : 0 < g)
    (hshort : ∀ j, C.μ j (C.ℓ j) < g) (hrep : S20SmallReplacements E D c₀)
    (hgeo : ∀ a b, 0 ≤ a → a < b → b ≤ C.L →
      ∃ c e, a ≤ c ∧ e ≤ b ∧ S20GeodesicPiece E C.γ c e)
    {U : Set (Space d)} (hU : IsOpen U) (hTU : C.T ⊆ U) (keep : Finset ℝ) :
    ∃ (n : ℕ) (M : S20MarkedCaterpillar E D ι (Fin n) c₀ g), M.T ⊆ U ∧ M.L = C.L ∧
      M.ℓ = C.ℓ ∧ M.ψ = C.ψ ∧ M.τ = C.τ ∧ M.μ = C.μ ∧ ∀ a ∈ keep, M.γ a = C.γ a := by
  classical
  rcases eq_or_lt_of_le C.hL with hL0 | hLpos
  · obtain ⟨M, hM⟩ := C.exists_marked_of_L_zero (D := D) (c₀ := c₀) hg hshort hL0.symm
    subst hM
    exact ⟨0, M, hTU, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  -- uniform continuity of the length function
  obtain ⟨δ, hδ, hΛu⟩ : ∃ δ > 0, ∀ a ∈ Icc 0 C.L, ∀ b ∈ Icc 0 C.L, |a - b| < δ →
      |C.Λ a - C.Λ b| < g / 4 := by
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous C.hΛc
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, h⟩ := huc (g / 4) (by positivity)
    refine ⟨δ, hδ, fun a ha b hb hab => ?_⟩
    have := h a ha b hb (by rwa [Real.dist_eq])
    rwa [Real.dist_eq] at this
  -- the partition
  set n : ℕ := ⌈C.L / δ⌉₊ + 1 with hn_def
  have hnR : (0 : ℝ) < n := by positivity
  have hLn : C.L / n < δ := by
    rw [div_lt_iff₀ hnR]
    have h1 := Nat.le_ceil (C.L / δ)
    have h2 : C.L / δ < n := by
      rw [hn_def]
      push_cast
      linarith
    rw [div_lt_iff₀ hδ] at h2
    linarith
  set p : ℕ → ℝ := fun i => i * C.L / n with hp_def
  have hp0 : p 0 = 0 := by simp [p]
  have hpn : p n = C.L := by
    simp only [p]
    field_simp
  have hpmono : Monotone p := fun i j hij => by
    simp only [p]
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this C.hL) hnR.le
  have hpstep : ∀ i, p (i + 1) - p i = C.L / n := by
    intro i
    simp only [p]
    push_cast
    ring
  have hplt : ∀ i, p i < p (i + 1) := fun i => by
    have := hpstep i
    have : 0 < C.L / n := div_pos hLpos hnR
    linarith
  have hpmem : ∀ i, i ≤ n → p i ∈ Icc 0 C.L := fun i hi =>
    ⟨hp0 ▸ hpmono (Nat.zero_le i), hpn ▸ hpmono hi⟩
  -- finite set to avoid
  set F : Finset ℝ := keep ∪ Finset.univ.image C.τ with hF
  have hτF : ∀ j, C.τ j ∈ F := fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mem_univ j))
  have hkeepF : ∀ a ∈ keep, a ∈ F := fun a ha => Finset.mem_union_left _ ha
  -- the compact obstacle of a window
  let K : ℝ → ℝ → Set (Space d) := fun c e =>
    C.γ '' (Icc 0 C.L \ Ioo c e) ∪ ⋃ j, C.ψ j '' Icc 0 (C.ℓ j)
  -- window data
  have hwin : ∀ i : ℕ, ∃ (c e t εx : ℝ) (R : ℝ → Space d) (sm sp u v a : ℝ), i < n →
      p i < c ∧ e < p (i + 1) ∧ (∀ x ∈ Icc c e, x ∉ F) ∧ S20GeodesicPiece E C.γ c e ∧
      t = (c + e) / 2 ∧ 0 < εx ∧ ball (C.γ t) εx ⊆ U ∧
      (∀ y ∈ K c e, 2 * εx ≤ dist y (C.γ t)) ∧
      S20SmallProtectedReplacement E D c₀ C.γ c e t εx ((e - c) / 2) (g / 4) R sm sp u v a := by
    intro i
    by_cases hi : i < n
    swap
    · exact ⟨0, 0, 0, 0, fun _ => 0, 0, 0, 0, 0, 0, fun h => absurd h hi⟩
    obtain ⟨a', b', ha', hab', hb', hF'⟩ := s20_exists_Icc_avoid (hplt i) F
    have ha'0 : 0 ≤ a' := ((hpmem i hi.le).1).trans ha'.le
    have hb'L : b' ≤ C.L := hb'.le.trans (hpmem (i + 1) hi).2
    obtain ⟨c, e, hc, he, hpiece⟩ := hgeo a' b' ha'0 hab' hb'L
    have hce : c < e := hpiece.1
    set t := (c + e) / 2 with ht
    have htce : t ∈ Ioo c e := ⟨by linarith, by linarith⟩
    have htL : t ∈ Icc 0 C.L := ⟨by linarith, by linarith⟩
    have hKc : IsCompact (K c e) :=
      ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (C.hγc.mono sdiff_subset)).union
        (isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (C.hψc j))
    have htK : C.γ t ∉ K c e := by
      rintro (⟨y, hy, hyt⟩ | hy)
      · have := C.hγi hy.1 htL hyt
        subst this
        exact hy.2 htce
      · obtain ⟨j, σ, hσ, hψ⟩ := mem_iUnion.mp hy
        rcases eq_or_lt_of_le hσ.1 with h0 | hpos
        · subst h0
          rw [C.hψ0 j] at hψ
          have := C.hγi (C.hτ j) htL hψ
          exact hF' t ⟨by linarith, by linarith⟩ (this ▸ hτF j)
        · exact C.hoff j σ ⟨hpos, hσ.2⟩ t htL hψ
    obtain ⟨θ, hθ, hfar⟩ := s20_exists_ball_avoid hKc htK
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU (C.γ t) (hTU (C.spine_mem_T htL))
    set εx := min (θ / 2) r
    have hεx : 0 < εx := lt_min (half_pos hθ) hr
    obtain ⟨R, sm, sp, u, v, a, hR⟩ := hrep C.γ c e hpiece t htce εx ((e - c) / 2) (g / 4) hεx
      (by linarith) (by positivity)
    refine ⟨c, e, t, εx, R, sm, sp, u, v, a, fun _ => ⟨by linarith, by linarith,
      fun x hx => hF' x ⟨by linarith [hx.1], by linarith [hx.2]⟩, hpiece, rfl, hεx,
      (ball_subset_ball (min_le_right _ _)).trans hrU, fun y hy => ?_, hR⟩⟩
    have := hfar y hy
    have : εx ≤ θ / 2 := min_le_left _ _
    linarith
  choose c e t εx R sm sp u v a hW using hwin
  -- basic window facts
  have hW' := fun i (hi : i < n) => hW i hi
  have hRep : ∀ i, i < n → S20SmallProtectedReplacement E D c₀ C.γ (c i) (e i) (t i) (εx i)
      ((e i - c i) / 2) (g / 4) (R i) (sm i) (sp i) (u i) (v i) (a i) :=
    fun i hi => (hW i hi).2.2.2.2.2.2.2.2
  have hsmc : ∀ i, i < n → c i < sm i ∧ sm i < t i ∧ t i < sp i ∧ sp i < e i := by
    intro i hi
    have ht : t i = (c i + e i) / 2 := (hW i hi).2.2.2.2.1
    obtain ⟨h1, h2, -⟩ := hRep i hi
    exact ⟨by linarith [h1.1], h1.2, h2.1, by linarith [h2.2]⟩
  have hord : ∀ i, i < n → sm i < sp i := fun i hi => by
    obtain ⟨-, h2, h3, -⟩ := hsmc i hi
    linarith
  have hpc : ∀ i, i < n → p i < c i := fun i hi => (hW i hi).1
  have hep : ∀ i, i < n → e i < p (i + 1) := fun i hi => (hW i hi).2.1
  have hsep : ∀ i j, i < j → j < n → sp i < sm j := by
    intro i j hij hj
    have h1 := (hsmc i (hij.trans hj)).2.2.2
    have h2 := hep i (hij.trans hj)
    have h3 := hpmono (Nat.succ_le_of_lt hij)
    have h4 := hpc j hj
    have h5 := (hsmc j hj).1
    linarith
  have hnotF : ∀ x ∈ F, ∀ i, i < n → x ∉ Ioo (sm i) (sp i) := by
    intro x hx i hi hxi
    obtain ⟨-, -, hF', -⟩ := hW i hi
    have := hsmc i hi
    exact hF' x ⟨by linarith [hxi.1], by linarith [hxi.2]⟩ hx
  have hR0 : ∀ i, i < n → R i 0 = C.γ (sm i) := fun i hi => by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hRep i hi
    exact h
  have hR1 : ∀ i, i < n → R i 1 = C.γ (sp i) := fun i hi => by
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hRep i hi
    exact h
  have hRcurve : ∀ i, i < n → E.IsCurve (R i) 0 1 := fun i hi => by
    obtain ⟨-, -, -, -, h, -⟩ := hRep i hi
    exact h
  have hRc : ∀ i, i < n → ContinuousOn (R i) (Icc 0 1) := fun i hi => by
    obtain ⟨-, -, -, -, -, h, -⟩ := hRep i hi
    exact h
  have hRi : ∀ i, i < n → InjOn (R i) (Icc 0 1) := fun i hi => by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := hRep i hi
    exact h
  have hRold : ∀ i, i < n → ∀ σ ∈ Ioo (0 : ℝ) 1, R i σ ∉ C.γ '' Icc (c i) (e i) := fun i hi => by
    obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hRep i hi
    exact h
  have hRball : ∀ i, i < n → MapsTo (R i) (Icc 0 1) (ball (C.γ (t i)) (εx i)) := fun i hi => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := hRep i hi
    exact h
  have hRlen : ∀ i, i < n → E.len (R i) 0 1 < ENNReal.ofReal (g / 4) := fun i hi => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hRep i hi
    exact h
  have hmark : ∀ i, i < n → 0 < u i ∧ u i < v i ∧ v i < 1 ∧ 0 < a i ∧
      E.len (R i) (u i) (v i) < ENNReal.ofReal (c₀ * a i) ∧
      ENNReal.ofReal (a i) < D (R i (u i), R i (v i)) := fun i hi => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hRep i hi
    exact h
  have hfar : ∀ i, i < n → ∀ y ∈ K (c i) (e i), 2 * εx i ≤ dist y (C.γ (t i)) :=
    fun i hi => (hW i hi).2.2.2.2.2.2.2.1
  have hεx : ∀ i, i < n → 0 < εx i := fun i hi => (hW i hi).2.2.2.2.2.1
  have hballU : ∀ i, i < n → ball (C.γ (t i)) (εx i) ⊆ U := fun i hi => (hW i hi).2.2.2.2.2.2.1
  have htL : ∀ i, i < n → t i ∈ Icc 0 C.L := fun i hi => by
    have := hsmc i hi
    have := hpc i hi
    have := hep i hi
    have := hpmem i hi.le
    have := hpmem (i + 1) hi
    exact ⟨by linarith [(hpmem i hi.le).1], by linarith [(hpmem (i + 1) hi).2]⟩
  -- replacements avoid the old spine and each other
  have hRoff : ∀ i, i < n → ∀ σ ∈ Ioo (0 : ℝ) 1, R i σ ∉ C.γ '' Icc 0 C.L := by
    rintro i hi σ hσ ⟨y, hy, hyR⟩
    by_cases hyce : y ∈ Ioo (c i) (e i)
    · exact hRold i hi σ hσ ⟨y, Ioo_subset_Icc_self hyce, hyR⟩
    · have h1 := hfar i hi (C.γ y) (Or.inl ⟨y, ⟨hy, hyce⟩, rfl⟩)
      have h2 := hRball i hi (Ioo_subset_Icc_self hσ)
      rw [mem_ball, ← hyR] at h2
      linarith [hεx i hi]
  have hRdisj : ∀ i j, i < n → j < n → i ≠ j → ∀ σ ∈ Ioo (0 : ℝ) 1, ∀ σ' ∈ Ioo (0 : ℝ) 1,
      R i σ ≠ R j σ' := by
    intro i j hi hj hij σ hσ σ' hσ' heq
    have hout : ∀ i j, i < n → j < n → i ≠ j → t j ∉ Ioo (c i) (e i) := by
      intro i j hi hj hij htj
      rcases lt_or_gt_of_ne hij with h | h
      · have := hsmc j hj
        have := hpc j hj
        have := hpmono (Nat.succ_le_of_lt h)
        have := hep i hi
        linarith [htj.2]
      · have := hsmc j hj
        have := hep j hj
        have := hpmono (Nat.succ_le_of_lt h)
        have := hpc i hi
        linarith [htj.1]
    have d1 := hfar i hi (C.γ (t j)) (Or.inl ⟨t j, ⟨htL j hj, hout i j hi hj hij⟩, rfl⟩)
    have d2 := hfar j hj (C.γ (t i)) (Or.inl ⟨t i, ⟨htL i hi, hout j i hj hi (Ne.symm hij)⟩, rfl⟩)
    have b1 := hRball i hi (Ioo_subset_Icc_self hσ)
    have b2 := hRball j hj (Ioo_subset_Icc_self hσ')
    rw [mem_ball, heq] at b1
    rw [mem_ball] at b2
    have := dist_triangle (C.γ (t j)) (R j σ') (C.γ (t i))
    rw [dist_comm (C.γ (t j)) (R j σ')] at this
    rw [dist_comm (C.γ (t i)) (C.γ (t j))] at d2
    linarith
  have hsep' : ∀ i j, i < j → j < n → sp i ≤ sm j := fun i j h1 h2 => (hsep i j h1 h2).le
  -- the new spine
  set γ' := s20Splice C.γ n sm sp R with hγ'
  have hγ'c : ContinuousOn γ' (Icc 0 C.L) :=
    s20Splice_continuousOn C.hγc hRc hord hsep' hR0 hR1
  have hγ'curve : E.IsCurve γ' 0 C.L := by
    refine ⟨C.hL, ?_⟩
    rw [hγ', s20Splice_pt]
    exact s20Splice_continuousOn C.hγcurve.2 (fun i hi => (hRcurve i hi).2) hord hsep'
      (fun i hi => by simp only [Function.comp, hR0 i hi])
      (fun i hi => by simp only [Function.comp, hR1 i hi])
  have hγ'i : InjOn γ' (Icc 0 C.L) := s20Splice_injOn C.hγi hRi hord hsep' hRoff hRdisj
  -- windows inside pieces
  have hpiece_gap : ∀ i, i < n → ∀ x, p i ≤ x → x ≤ sm i → ∀ j, j < n → x ∉ Ioo (sm j) (sp j) := by
    intro i hi x hx1 hx2 j hj hxj
    rcases lt_trichotomy j i with h | rfl | h
    · have := hsep j i h hi
      have := (hsmc j hj).2.2.2
      have := hep j hj
      have := hpmono (Nat.succ_le_of_lt h)
      linarith [hxj.2]
    · linarith [hxj.1]
    · have := hsep i j h hj
      have := hord i hi
      linarith [hxj.1]
  have hpiece_gap' : ∀ i, i < n → ∀ x, sp i ≤ x → x ≤ p (i + 1) →
      ∀ j, j < n → x ∉ Ioo (sm j) (sp j) := by
    intro i hi x hx1 hx2 j hj hxj
    rcases lt_trichotomy j i with h | rfl | h
    · have := hsep j i h hi
      have := hord i hi
      linarith [hxj.2]
    · linarith [hxj.2]
    · have := hpc j hj
      have := (hsmc j hj).1
      have := hpmono (Nat.succ_le_of_lt h)
      linarith [hxj.1]
  -- piece lengths
  have hpiece_len : ∀ i, i < n → E.len γ' (p i) (p (i + 1)) < ENNReal.ofReal (g / 2) := by
    intro i hi
    have hs := hsmc i hi
    have h1 : p i ≤ sm i := by linarith [hpc i hi]
    have h3 : sp i ≤ p (i + 1) := by linarith [hep i hi]
    have hsplit : E.len γ' (p i) (p (i + 1)) =
        E.len γ' (p i) (sm i) + E.len γ' (sm i) (sp i) + E.len γ' (sp i) (p (i + 1)) := by
      rw [E.len_add γ' h1 (hord i hi).le, E.len_add γ' (h1.trans (hord i hi).le) h3]
    have ha : E.len γ' (p i) (sm i) = E.len C.γ (p i) (sm i) :=
      s20Splice_len_gap E fun x hx => hpiece_gap i hi x hx.1 hx.2
    have hc' : E.len γ' (sp i) (p (i + 1)) = E.len C.γ (sp i) (p (i + 1)) :=
      s20Splice_len_gap E fun x hx => hpiece_gap' i hi x hx.1 hx.2
    have hb : E.len γ' (sm i) (sp i) = E.len (R i) 0 1 := by
      rw [s20Splice_len_window E hord hsep' hR0 hR1 hi le_rfl (hord i hi).le le_rfl, s20aff_left,
        s20aff_right (hord i hi)]
    have hold : E.len C.γ (p i) (sm i) + E.len C.γ (sp i) (p (i + 1)) ≤
        E.len C.γ (p i) (p (i + 1)) := by
      have e1 := E.len_add C.γ h1 ((hord i hi).le.trans h3)
      have e2 := E.len_add C.γ (hord i hi).le h3
      calc E.len C.γ (p i) (sm i) + E.len C.γ (sp i) (p (i + 1))
          ≤ E.len C.γ (p i) (sm i) + (E.len C.γ (sm i) (sp i) + E.len C.γ (sp i) (p (i + 1))) :=
            add_le_add le_rfl (le_add_left le_rfl)
        _ = E.len C.γ (p i) (p (i + 1)) := by rw [e2, e1]
    have hpq := C.hΛ (p i) (p (i + 1)) (hpmem i hi.le).1 (hplt i).le (hpmem (i + 1) hi).2
    have hΛlt : C.Λ (p (i + 1)) - C.Λ (p i) < g / 4 := by
      have := hΛu (p (i + 1)) (hpmem (i + 1) hi) (p i) (hpmem i hi.le) (by
        rw [hpstep i, abs_of_pos (div_pos hLpos hnR)]
        exact hLn)
      exact lt_of_le_of_lt (le_abs_self _) this
    have hold' : E.len C.γ (p i) (sm i) + E.len C.γ (sp i) (p (i + 1)) < ENNReal.ofReal (g / 4) :=
      lt_of_le_of_lt (hold.trans_eq hpq) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hΛlt)
    rw [hsplit, ha, hb, hc', add_comm (E.len C.γ (p i) (sm i)), add_assoc,
      add_comm (E.len C.γ (p i) (sm i))]
    calc E.len (R i) 0 1 + (E.len C.γ (sp i) (p (i + 1)) + E.len C.γ (p i) (sm i))
        < ENNReal.ofReal (g / 4) + ENNReal.ofReal (g / 4) :=
          ENNReal.add_lt_add (hRlen i hi) (by rw [add_comm]; exact hold')
      _ = ENNReal.ofReal (g / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  -- finite total length
  have hfin_p : ∀ m, m ≤ n → E.len γ' 0 (p m) ≠ ∞ := by
    intro m
    induction m with
    | zero => intro _; rw [hp0, E.len_self]; exact ENNReal.zero_ne_top
    | succ m ih =>
      intro hm
      rw [← hp0, ← E.len_add γ' (hpmono (Nat.zero_le m)) (hplt m).le, hp0]
      exact ENNReal.add_ne_top.mpr ⟨ih (Nat.le_of_succ_le hm),
        ((hpiece_len m (Nat.lt_of_succ_le hm)).trans ENNReal.ofReal_lt_top).ne⟩
  have hfin : E.len γ' 0 C.L ≠ ∞ := hpn ▸ hfin_p n le_rfl
  obtain ⟨Λ', hΛ', hΛ'm, hΛ'c, -⟩ := s20_exists_lengthFun E hγ'curve hfin
  have hpiece_Λ : ∀ i, i < n → Λ' (p (i + 1)) - Λ' (p i) < g / 2 := by
    intro i hi
    have h := hpiece_len i hi
    rw [hΛ' (p i) (p (i + 1)) (hpmem i hi.le).1 (hplt i).le (hpmem (i + 1) hi).2] at h
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h)
  -- off-window points keep the old spine
  have hγ'_out : ∀ x, (∀ i, i < n → x ∉ Ioo (sm i) (sp i)) → γ' x = C.γ x :=
    fun x hx => s20Splice_out hx
  have hγ'_in : ∀ i, i < n → ∀ x ∈ Ioo (sm i) (sp i), γ' x = R i (s20aff (sm i) (sp i) x) :=
    fun i hi x hx => s20Splice_in hsep' hi hx
  -- marks
  set s' : Fin n → ℝ := fun m => sm m + u m * (sp m - sm m) with hs'
  set t' : Fin n → ℝ := fun m => sm m + v m * (sp m - sm m) with ht'
  have hs'mem : ∀ m : Fin n, s' m ∈ Ioo (sm m) (sp m) := by
    intro m
    obtain ⟨hu, huv, hv, -⟩ := hmark m m.2
    have := hord m m.2
    exact ⟨by simp only [s']; nlinarith, by simp only [s']; nlinarith⟩
  have ht'mem : ∀ m : Fin n, t' m ∈ Ioo (sm m) (sp m) := by
    intro m
    obtain ⟨hu, huv, hv, -⟩ := hmark m m.2
    have := hord m m.2
    exact ⟨by simp only [t']; nlinarith, by simp only [t']; nlinarith⟩
  have hst' : ∀ m : Fin n, s' m < t' m := by
    intro m
    obtain ⟨hu, huv, hv, -⟩ := hmark m m.2
    have := hord m m.2
    simp only [s', t']
    nlinarith
  have hwinL : ∀ i, i < n → 0 ≤ sm i ∧ sp i ≤ C.L := fun i hi => by
    have := hsmc i hi
    have := hpc i hi
    have := hep i hi
    exact ⟨by linarith [(hpmem i hi.le).1], by linarith [(hpmem (i + 1) hi).2]⟩
  refine ⟨n,
    { L := C.L, γ := γ', Λ := Λ', ℓ := C.ℓ, ψ := C.ψ, μ := C.μ, τ := C.τ, hL := C.hL,
      hγc := hγ'c, hγi := hγ'i, hγcurve := hγ'curve, hΛ := hΛ', hΛm := hΛ'm, hΛc := hΛ'c,
      hℓ := C.hℓ, hψc := C.hψc, hψi := C.hψi, hψcurve := C.hψcurve, hμ := C.hμ,
      hμ0 := C.hμ0, hμm := C.hμm, hμc := C.hμc, hτ := C.hτ,
      hψ0 := fun j => by rw [hγ'_out _ (hnotF _ (hτF j))]; exact C.hψ0 j,
      hoff := ?_, hdisj := C.hdisj,
      s := s', t := t', a := fun m => a m,
      hs := fun m => by
        have := (hs'mem m).1
        exact (hwinL m m.2).1.trans this.le,
      hst := hst',
      ht := fun m => ((ht'mem m).2.le).trans (hwinL m m.2).2,
      hτm := fun j m hjm => hnotF _ (hτF j) m m.2
        ⟨lt_of_lt_of_le (hs'mem m).1 hjm.1, lt_of_le_of_lt hjm.2 (ht'mem m).2⟩,
      hmark_len := ?_, hmark_low := ?_, ha := fun m => (hmark m m.2).2.2.2.1, hg := hg,
      hgap := ?_, hshort := hshort }, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · -- pendants stay off the new spine
    intro j σ hσ x hx heq
    by_cases hxw : ∃ i, i < n ∧ x ∈ Ioo (sm i) (sp i)
    · obtain ⟨i, hi, hxi⟩ := hxw
      rw [hγ'_in i hi x hxi] at heq
      have h1 := hfar i hi (C.ψ j σ) (Or.inr (mem_iUnion.mpr ⟨j, σ, Ioc_subset_Icc_self hσ, rfl⟩))
      have h2 := hRball i hi (Ioo_subset_Icc_self (s20aff_mem_Ioo hxi))
      rw [mem_ball, ← heq] at h2
      linarith [hεx i hi]
    · rw [hγ'_out x fun i hi hxi => hxw ⟨i, hi, hxi⟩] at heq
      exact C.hoff j σ hσ x hx heq
  · -- strict length test
    intro m
    have hlen := hΛ' (s' m) (t' m) ((hwinL m m.2).1.trans (hs'mem m).1.le) (hst' m).le
      ((ht'mem m).2.le.trans (hwinL m m.2).2)
    rw [s20Splice_len_window E hord hsep' hR0 hR1 m.2 (hs'mem m).1.le (hst' m).le
      (ht'mem m).2.le] at hlen
    simp only [s', t'] at hlen
    rw [s20aff_point (hord m m.2), s20aff_point (hord m m.2)] at hlen
    have := (hmark m m.2).2.2.2.2.1
    rw [hlen] at this
    exact ((ENNReal.ofReal_lt_ofReal_iff'.mp this).1)
  · -- strict lower test
    intro m

    rw [hγ'_in m m.2 _ (hs'mem m), hγ'_in m m.2 _ (ht'mem m)]
    simp only [s', t']
    rw [s20aff_point (hord m m.2), s20aff_point (hord m m.2)]
    exact (hmark m m.2).2.2.2.2.2
  · -- the gap bound
    intro b₁ b₂ hb₁ hb₁₂ hb₂ hno
    have hb₁L : b₁ ∈ Icc 0 C.L := ⟨hb₁, hb₁₂.trans hb₂⟩
    have hb₂L : b₂ ∈ Icc 0 C.L := ⟨hb₁.trans hb₁₂, hb₂⟩
    set k := Nat.findGreatest (fun i => p i ≤ b₁) n with hk
    have hk1 : p k ≤ b₁ := Nat.findGreatest_spec (P := fun i => p i ≤ b₁) (Nat.zero_le n)
      (by simp only [hp0]; exact hb₁)
    have hkn : k ≤ n := Nat.findGreatest_le n
    have hk2 : k < n → b₁ < p (k + 1) := fun h =>
      lt_of_not_ge (Nat.findGreatest_is_greatest (Nat.lt_succ_self k) (Nat.succ_le_of_lt h))
    have hΛb₁ : Λ' (p k) ≤ Λ' b₁ := hΛ'm (hpmem k hkn) hb₁L hk1
    by_cases hk2n : k + 2 ≤ n
    · by_cases hb₂k : b₂ ≤ p (k + 2)
      · have hΛb₂ : Λ' b₂ ≤ Λ' (p (k + 2)) := hΛ'm hb₂L (hpmem (k + 2) hk2n) hb₂k
        have e1 := hpiece_Λ k (by omega)
        have e2 := hpiece_Λ (k + 1) (by omega)
        linarith
      · exfalso
        have hk1n : k + 1 < n := by omega
        apply hno ⟨k + 1, hk1n⟩
        have h1 := hk2 (by omega)
        have h2 := hpc (k + 1) hk1n
        have h3 := (hsmc (k + 1) hk1n).1
        have h4 := (hs'mem ⟨k + 1, hk1n⟩).1
        have h5 := (ht'mem ⟨k + 1, hk1n⟩).2
        have h6 := (hsmc (k + 1) hk1n).2.2.2
        have h7 := hep (k + 1) hk1n
        simp only at h4 h5
        constructor <;> linarith
    · rcases Nat.lt_or_ge k n with hkn' | hkn'
      · have hkeq : k + 1 = n := by omega
        have hb₂k : b₂ ≤ p (k + 1) := by rw [hkeq, hpn]; exact hb₂
        have hΛb₂ : Λ' b₂ ≤ Λ' (p (k + 1)) := hΛ'm hb₂L (hpmem (k + 1) (by omega)) hb₂k
        have := hpiece_Λ k hkn'
        linarith
      · have hkeq : k = n := le_antisymm hkn hkn'
        have h1 : C.L ≤ b₁ := by rw [← hpn, ← hkeq]; exact hk1
        have e1 : b₁ = b₂ := le_antisymm hb₁₂ (hb₂.trans h1)
        rw [e1, sub_self]
        exact hg
  · -- the new carrier stays in U
    rintro x (⟨y, hy, rfl⟩ | hx)
    · by_cases hyw : ∃ i, i < n ∧ y ∈ Ioo (sm i) (sp i)
      · obtain ⟨i, hi, hyi⟩ := hyw
        change γ' y ∈ U
        rw [hγ'_in i hi y hyi]
        exact hballU i hi (hRball i hi (Ioo_subset_Icc_self (s20aff_mem_Ioo hyi)))
      · change γ' y ∈ U
        rw [hγ'_out y fun i hi hyi => hyw ⟨i, hi, hyi⟩]
        exact hTU (C.spine_mem_T hy)
    · obtain ⟨j, σ, hσ, rfl⟩ := mem_iUnion.mp hx
      exact hTU (C.pend_mem_T hσ)
  · intro x hx
    exact hγ'_out x (hnotF x (hkeepF x hx))

end S20Caterpillar

end PositiveQMetric
