import PositiveQMetric.S20.Restoration

/-!
# The depth-independent choices of SV-20.19–SV-20.20

Proof of Proposition 13.42, paper p. 94, text lines 4909–4925. Before the discount depth,
the constants of the uniform restoration argument are chosen from the protected tree, the
lower semicontinuity of `D` at the mark endpoints (the global strict mark test), the
compact lower barrier of `E` on the buffer, and the tree inverse modulus. This shows the
fixed hypotheses of `exists_depth_uniform_restoration` are satisfiable, in this order:
lsc radii and `δbig`; the near-case threshold `εN`; the box radii and neighbourhoods at
`u`, then at `v` (finer than the `u`-neighbourhood); `δsm`; the barrier `bar`; the
excursion threshold `εT`; the modulus `ζ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

/-- A sup-norm box lies in a Euclidean ball. -/
theorem s20_dist_le_of_mem_obox {d : ℕ} {x c : Space d} {θ : ℝ} (hθ : 0 ≤ θ)
    (hx : x ∈ obox c θ) : dist x c ≤ ((d : ℝ) + 1) * θ := by
  rw [EuclideanSpace.dist_eq]
  rw [Real.sqrt_le_left (by positivity)]
  have hterm : ∀ i, dist (x i) (c i) ^ 2 ≤ θ ^ 2 := fun i => by
    rw [Real.dist_eq]
    have := hx i
    have h0 := abs_nonneg (x i - c i)
    nlinarith
  calc ∑ i, dist (x i) (c i) ^ 2 ≤ ∑ _i : Fin d, θ ^ 2 := Finset.sum_le_sum fun i _ => hterm i
    _ = (d : ℝ) * θ ^ 2 := by simp
    _ ≤ (((d : ℝ) + 1) * θ) ^ 2 := by nlinarith [sq_nonneg θ, sq_nonneg ((d : ℝ) * θ)]

/-- A positive lower bound for a finite positive family. -/
theorem s20_exists_pos_lower {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ m > 0, ∀ i, m ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- A point outside a closed set has a small sup-norm box outside it. -/
theorem s20_exists_box_avoid {d : ℕ} {K : Set (Space d)} (hK : IsClosed K) {v : Space d}
    (hv : v ∉ K) : ∃ θ > 0, Disjoint K (obox v θ) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl v hv
  refine ⟨r / ((d : ℝ) + 2), by positivity, ?_⟩
  rw [disjoint_left]
  intro x hxK hxb
  apply hball _ hxK
  rw [mem_ball]
  have := s20_dist_le_of_mem_obox (by positivity) hxb
  calc dist x v ≤ ((d : ℝ) + 1) * (r / ((d : ℝ) + 2)) := this
    _ < r := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-- Fixed neighbourhood data at one cut, from `s20_exists_cut_neighbourhoods`. -/
theorem s20_exists_cutFixed {d : ℕ} {left right : Set (Space d)} {c : Space d}
    (hL : IsCompact left) (hR : IsCompact right) (hLR : left ∩ right ⊆ {c})
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ F : S20CutFixed c left right, F.θ = θ ∧ 0 < F.δ := by
  obtain ⟨δ, FL, FR, NL, NR, hδ, hFL, hFR, hNL, hNR, hLN, hRN, hFLout, hFRout, hFF, hNF, hFN,
    hfarL, hfarR⟩ := s20_exists_cut_neighbourhoods hL hR hLR hθ
  exact ⟨⟨θ, δ, FL, FR, NL, NR, hFL, hFR, hFLout, hFF, hNF, hFN, hfarL, hfarR, hNL, hNR, hLN,
    hRN⟩, rfl, hδ⟩

/-- The depth-independent choices of SV-20.19–SV-20.20 exist. -/
theorem s20_exists_fixed_choices {d : ℕ} {E D : ExtMetric (Space d)}
    (hDlscF : LowerSemicontinuous (fun p : Space d × Space d => D p))
    {U T : Set (Space d)} {c₀ δtree : ℝ} (MT : S20MarkedTree E D U T c₀ δtree)
    (hLuc : ∀ i, IsCompact (MT.Lu i)) (hRuc : ∀ i, IsCompact (MT.Ru i))
    (hLvc : ∀ i, IsCompact (MT.Lv i)) (hRvc : ∀ i, IsCompact (MT.Rv i))
    (hLuRu : ∀ i, MT.Lu i ∩ MT.Ru i ⊆ {MT.u i}) (hLvRv : ∀ i, MT.Lv i ∩ MT.Rv i ⊆ {MT.v i})
    (hvLu : ∀ i, MT.v i ∉ MT.Lu i) (huv_ne : ∀ i, MT.u i ≠ MT.v i)
    (hnearU : ∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ T, x ∈ obox (MT.u i) θ → MT.dT x (MT.u i) < ε)
    (hnearV : ∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ T, x ∈ obox (MT.v i) θ → MT.dT x (MT.v i) < ε)
    (hbarrier : ∀ δ > 0, ∃ b > 0, ∀ x y, x ∈ U → y ∈ U → E (x, y) < ENNReal.ofReal b →
      dist x y < δ)
    {gap : ℝ} (hgap : 0 < gap) :
    ∃ (εN εT δsm δbig bar ζ : ℝ) (Fu : ∀ i, S20CutFixed (MT.u i) (MT.Lu i) (MT.Ru i))
      (Fv : ∀ i, S20CutFixed (MT.v i) (MT.Lv i) (MT.Rv i)),
      0 ≤ εN ∧ 0 ≤ εT ∧ 0 < ζ ∧ 0 < δsm ∧ 0 ≤ δbig ∧ εT < bar ∧ 2 * (εN + εT) < gap ∧
      (∀ i, 0 < (Fu i).θ) ∧ (∀ i, 0 < (Fv i).θ) ∧
      (∀ x y, x ∈ U → y ∈ U → E (x, y) < ENNReal.ofReal bar → dist x y < δsm) ∧
      (∀ x y (hx : x ∈ U) (hy : y ∈ U), x ∈ T → y ∈ T →
        E.internal U (⟨x, hx⟩, ⟨y, hy⟩) < ENNReal.ofReal ζ → MT.dT x y < εT) ∧
      (∀ i x y, dist x (MT.u i) < δsm + δbig → dist y (MT.v i) < δsm + δbig →
        ENNReal.ofReal (MT.aR i) < D (x, y)) ∧
      (∀ i, δsm ≤ (Fu i).δ) ∧ (∀ i, δsm ≤ (Fv i).δ) ∧
      (∀ i, 2 * (δsm + δbig) ≤ dist (MT.u i) (MT.v i)) ∧
      (∀ i, Disjoint (MT.Lu i) (obox (MT.v i) (Fv i).θ)) ∧
      (∀ i, MT.v i ∉ obox (MT.u i) (Fu i).θ) ∧
      (∀ i, ∀ x ∈ T, x ∈ obox (MT.u i) (Fu i).θ → MT.dT x (MT.u i) < εN) ∧
      (∀ i, ∀ x ∈ T, x ∈ obox (MT.v i) (Fv i).θ → MT.dT x (MT.v i) < εN) ∧
      (∀ i x, x ∈ obox (MT.u i) (Fu i).θ → dist x (MT.u i) < δbig) ∧
      (∀ i x, x ∈ obox (MT.v i) (Fv i).θ →
        dist x (MT.v i) < δbig ∧ δsm + dist x (MT.v i) ≤ (Fu i).δ) := by
  classical
  haveI := MT.fin
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  -- lsc radii at the mark endpoints
  have hr : ∀ i, ∃ r > 0, ∀ x y, dist x (MT.u i) < r → dist y (MT.v i) < r →
      ENNReal.ofReal (MT.aR i) < D (x, y) := by
    intro i
    have hev := hDlscF (MT.u i, MT.v i) _ (MT.mark_lower i)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨r, hr, fun x y hx hy => hball ?_⟩
    rw [Prod.dist_eq]
    exact max_lt hx hy
  choose r hrpos hrlsc using hr
  obtain ⟨δbig, hδbig, hδbigle⟩ := s20_exists_pos_lower
    (fun i => min (r i / 2) (dist (MT.u i) (MT.v i) / 4))
    (fun i => lt_min (half_pos (hrpos i)) (by have := dist_pos.mpr (huv_ne i); positivity))
  set εN : ℝ := gap / 8 with hεN
  have hεNpos : 0 < εN := by positivity
  -- radii and neighbourhoods at `u`
  have hθu : ∀ i, ∃ θ > 0, (∀ x ∈ T, x ∈ obox (MT.u i) θ → MT.dT x (MT.u i) < εN) ∧
      MT.v i ∉ obox (MT.u i) θ ∧ ∀ x, x ∈ obox (MT.u i) θ → dist x (MT.u i) < δbig := by
    intro i
    obtain ⟨θ₁, hθ₁, hnear⟩ := hnearU i εN hεNpos
    obtain ⟨θ₂, hθ₂, hdisj⟩ := s20_exists_box_avoid (isClosed_singleton (x := MT.v i))
      (by simpa using (huv_ne i))
    set θ := min (min θ₁ θ₂) (δbig / ((d : ℝ) + 1)) / 2 with hθ
    have hθpos : 0 < θ := by
      have : 0 < min (min θ₁ θ₂) (δbig / ((d : ℝ) + 1)) :=
        lt_min (lt_min hθ₁ hθ₂) (by positivity)
      positivity
    have hθ₁' : θ ≤ θ₁ := by
      have : min (min θ₁ θ₂) (δbig / ((d : ℝ) + 1)) ≤ θ₁ :=
        (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hθ₂' : θ ≤ θ₂ := by
      have : min (min θ₁ θ₂) (δbig / ((d : ℝ) + 1)) ≤ θ₂ :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hθ₃' : θ < δbig / ((d : ℝ) + 1) := by
      have : min (min θ₁ θ₂) (δbig / ((d : ℝ) + 1)) ≤ δbig / ((d : ℝ) + 1) := min_le_right _ _
      have : 0 < δbig / ((d : ℝ) + 1) := by positivity
      linarith
    refine ⟨θ, hθpos, fun x hx hxb => hnear x hx (fun j => (hxb j).trans_le hθ₁'), ?_, ?_⟩
    · intro hv
      have hv' : MT.u i ∈ obox (MT.v i) θ₂ := fun j => by
        have := hv j
        rw [abs_sub_comm] at this
        exact this.trans_le hθ₂'
      exact disjoint_left.mp hdisj (mem_singleton _) (by
        simpa using (show MT.v i ∈ obox (MT.u i) θ₂ from fun j => (hv j).trans_le hθ₂'))
    · intro x hx
      have := s20_dist_le_of_mem_obox hθpos.le hx
      calc dist x (MT.u i) ≤ ((d : ℝ) + 1) * θ := this
        _ < δbig := by rw [lt_div_iff₀ hd1] at hθ₃'; linarith
  choose θu hθupos hθunear hθuv hθubox using hθu
  have hFu : ∀ i, ∃ F : S20CutFixed (MT.u i) (MT.Lu i) (MT.Ru i), F.θ = θu i ∧ 0 < F.δ :=
    fun i => s20_exists_cutFixed (hLuc i) (hRuc i) (hLuRu i) (hθupos i)
  choose Fu hFuθ hFuδ using hFu
  -- radii and neighbourhoods at `v`, finer than the `u` neighbourhood
  have hθv : ∀ i, ∃ θ > 0, (∀ x ∈ T, x ∈ obox (MT.v i) θ → MT.dT x (MT.v i) < εN) ∧
      Disjoint (MT.Lu i) (obox (MT.v i) θ) ∧ ∀ x, x ∈ obox (MT.v i) θ →
        dist x (MT.v i) < δbig ∧ dist x (MT.v i) < (Fu i).δ / 2 := by
    intro i
    obtain ⟨θ₁, hθ₁, hnear⟩ := hnearV i εN hεNpos
    obtain ⟨θ₂, hθ₂, hdisj⟩ := s20_exists_box_avoid (hLuc i).isClosed (hvLu i)
    set m := min δbig ((Fu i).δ / 2) with hm
    have hmpos : 0 < m := lt_min hδbig (half_pos (hFuδ i))
    set θ := min (min θ₁ θ₂) (m / ((d : ℝ) + 1)) / 2 with hθ
    have hθpos : 0 < θ := by
      have : 0 < min (min θ₁ θ₂) (m / ((d : ℝ) + 1)) := lt_min (lt_min hθ₁ hθ₂) (by positivity)
      positivity
    have hθ₁' : θ ≤ θ₁ := by
      have : min (min θ₁ θ₂) (m / ((d : ℝ) + 1)) ≤ θ₁ :=
        (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hθ₂' : θ ≤ θ₂ := by
      have : min (min θ₁ θ₂) (m / ((d : ℝ) + 1)) ≤ θ₂ :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hθ₃' : θ < m / ((d : ℝ) + 1) := by
      have : min (min θ₁ θ₂) (m / ((d : ℝ) + 1)) ≤ m / ((d : ℝ) + 1) := min_le_right _ _
      have : 0 < m / ((d : ℝ) + 1) := by positivity
      linarith
    refine ⟨θ, hθpos, fun x hx hxb => hnear x hx (fun j => (hxb j).trans_le hθ₁'),
      hdisj.mono_right (fun x hx j => (hx j).trans_le hθ₂'), fun x hx => ?_⟩
    have h1 := s20_dist_le_of_mem_obox hθpos.le hx
    have h2 : ((d : ℝ) + 1) * θ < m := by rw [lt_div_iff₀ hd1] at hθ₃'; linarith
    exact ⟨by linarith [min_le_left δbig ((Fu i).δ / 2)],
      by linarith [min_le_right δbig ((Fu i).δ / 2)]⟩
  choose θv hθvpos hθvnear hθvLu hθvbox using hθv
  have hFv : ∀ i, ∃ F : S20CutFixed (MT.v i) (MT.Lv i) (MT.Rv i), F.θ = θv i ∧ 0 < F.δ :=
    fun i => s20_exists_cutFixed (hLvc i) (hRvc i) (hLvRv i) (hθvpos i)
  choose Fv hFvθ hFvδ using hFv
  -- the small scale
  obtain ⟨δ₁, hδ₁, hδ₁le⟩ := s20_exists_pos_lower
    (fun i => min ((Fu i).δ / 2) ((Fv i).δ)) (fun i => lt_min (half_pos (hFuδ i)) (hFvδ i))
  set δsm := min δ₁ δbig with hδsm
  have hδsmpos : 0 < δsm := lt_min hδ₁ hδbig
  have hδsm₁ : δsm ≤ δ₁ := min_le_left _ _
  have hδsm₂ : δsm ≤ δbig := min_le_right _ _
  obtain ⟨bar, hbar, hbarP⟩ := hbarrier δsm hδsmpos
  set εT := min (bar / 2) εN with hεT
  have hεTpos : 0 < εT := lt_min (half_pos hbar) hεNpos
  obtain ⟨ζ, hζ, hζP⟩ := MT.modulus εT hεTpos
  have hδu' : ∀ i, δsm ≤ (Fu i).δ / 2 := fun i =>
    hδsm₁.trans ((hδ₁le i).trans (min_le_left _ _))
  refine ⟨εN, εT, δsm, δbig, bar, ζ, Fu, Fv, hεNpos.le, hεTpos.le, hζ, hδsmpos, hδbig.le,
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hbar), ?_,
    fun i => (hFuθ i).symm ▸ hθupos i, fun i => (hFvθ i).symm ▸ hθvpos i, hbarP,
    fun x y hx hy hxT hyT h => hζP x y hx hy hxT hyT h, ?_, fun i => (hδu' i).trans
      (half_le_self (hFuδ i).le), fun i => hδsm₁.trans ((hδ₁le i).trans (min_le_right _ _)),
    ?_, fun i => hFvθ i ▸ hθvLu i, fun i => hFuθ i ▸ hθuv i,
    fun i x hx hxb => hθunear i x hx (hFuθ i ▸ hxb), fun i x hx hxb => hθvnear i x hx (hFvθ i ▸ hxb),
    fun i x hxb => hθubox i x (hFuθ i ▸ hxb), fun i x hxb => ?_⟩
  · have : εT ≤ εN := min_le_right _ _
    rw [hεN] at this ⊢
    linarith
  · intro i x y hx hy
    have h1 : δsm + δbig ≤ r i := by
      have := (hδbigle i).trans (min_le_left _ _)
      linarith
    exact hrlsc i x y (hx.trans_le h1) (hy.trans_le h1)
  · intro i
    have := (hδbigle i).trans (min_le_right _ _)
    linarith
  · obtain ⟨h1, h2⟩ := hθvbox i x (hFvθ i ▸ hxb)
    exact ⟨h1, by linarith [hδu' i]⟩

#print axioms s20_exists_fixed_choices

end PositiveQMetric
