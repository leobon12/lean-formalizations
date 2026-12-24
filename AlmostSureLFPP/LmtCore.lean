import AlmostSureLFPP.SkelB4

/-!
# Step B7, second part: the local match along converging pairs (one realization of the limit)

`T_k → M` and `D_k → M`, where `D_k` is itself the limit of path metrics `T_{k,m}`, `m → ∞`. J19a and J19b speak about one limit metric; curves of the varying metrics `D_k` are replaced by curves of `T_{k,m_k}` with `m_k` large (`Diag`).
`match_to`: `D_k`-arms have `T_k`-partners; `match_from`: `T_k`-arms have `D_k`-partners, for `k` large.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Lmt
open Skel
variable {d : ℕ}

/-! ### Small geometry -/

theorem mem_cbox_symm {x y : Space d} {r : ℝ} (h : x ∈ cbox y r) : y ∈ cbox x r := fun i => by rw [abs_sub_comm]; exact h i

theorem mem_cbox_trans {x y z : Space d} {r s : ℝ} (h : x ∈ cbox y r) (h' : y ∈ cbox z s) : x ∈ cbox z (r + s) := fun i => by
  have h1 := abs_add_le (x i - y i) (y i - z i)
  rw [sub_add_sub_cancel] at h1
  linarith [h i, h' i]

theorem mem_cbox_mono {x y : Space d} {r s : ℝ} (h : x ∈ cbox y r) (hr : r ≤ s) : x ∈ cbox y s := fun i => (h i).trans hr

theorem eventually_cbox {x : ℕ → Space d} {y : Space d} (h : Tendsto x atTop (𝓝 y)) {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, x n ∈ cbox y r := by
  have h1 : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (y i)) := fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto y).comp h
  refine eventually_all.2 fun i => ?_
  filter_upwards [(Metric.tendsto_nhds.1 (h1 i)) r hr] with n hn
  exact hn.le

theorem isClosed_cbox (y : Space d) (r : ℝ) : IsClosed (cbox y r) := (isCompact_cbox y r).isClosed

theorem nb_shl_buf {r : ℝ} (hr : r < 1 / 4) : nb r (shl (0 : Space d) 1) ⊆ buf 0 1 := by
  rintro x ⟨y, hy, hx⟩
  refine ⟨fun i => ?_, fun h => hy.2 fun i => ?_⟩
  · have h1 := abs_add_le (x i - y i) (y i - (0 : Space d) i)
    rw [sub_add_sub_cancel] at h1
    linarith [hx i, hy.1 i]
  · have h1 := abs_add_le (y i - x i) (x i - (0 : Space d) i)
    have h2 := hx i
    rw [abs_sub_comm] at h2
    rw [sub_add_sub_cancel] at h1
    linarith [h i]

theorem nb_shl_cbox {r : ℝ} (hr : r ≤ 1) : nb r (shl (0 : Space d) 1) ⊆ cbox 0 3 := by
  rintro x ⟨y, hy, hx⟩ i
  have h1 := abs_add_le (x i - y i) (y i - (0 : Space d) i)
  rw [sub_add_sub_cancel] at h1
  linarith [hx i, hy.1 i]

/-! ### The setting -/

/-- `D_k` is the limit of `T_{k,m}` as `m → ∞`, and the diagonal sequences converge to `M`, also along subsequences. -/
structure Diag (ψ : ℝ) (f : ℕ → C(Space d, ℝ)) (M : LSCMetric (Space d)) (D : ℕ → LSCMetric (Space d)) (θ : ℕ → ℕ → C(Space d, ℝ)) (N : ℕ → ℕ) : Prop where
  row : ∀ k, Lim ψ 1 f (D k) (θ k)
  diag : ∀ s m : ℕ → ℕ, StrictMono s → (∀ k, N (s k) ≤ m k) → Lim ψ 1 f M fun k => θ (s k) (m k)

theorem lim_comp {ψ C : ℝ} {f : ℕ → C(Space d, ℝ)} {M : LSCMetric (Space d)} {φ : ℕ → C(Space d, ℝ)} (h : Lim ψ C f M φ) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) : Lim ψ C f M (fun n => φ (s n)) :=
  ⟨h.1, h.2, h.3, h.4, h.5, let ⟨E, h1, h2⟩ := h.6; ⟨E, fun i => (h1 i).comp hs, h2⟩⟩

variable {ψ : ℝ} {f : ℕ → C(Space d, ℝ)} {M : LSCMetric (Space d)} {D : ℕ → LSCMetric (Space d)} {θ : ℕ → ℕ → C(Space d, ℝ)} {N : ℕ → ℕ} {φ : ℕ → C(Space d, ℝ)}

/-- the form of `¬ LocalMatch` which is used -/
theorem not_match {F G : ExtMetric (Space d)} {cap η ζ : ℝ} (h : ¬ LocalMatch F G 1 1 0 1 cap η ζ) : ∃ (P : ℝ → Space d) (a b : ℝ), IsArm F 0 1 P a b ∧ F.len P a b ≤ ENNReal.ofReal cap ∧
    ∀ (P' : ℝ → Space d) (a' b' : ℝ), FinCurve G (buf 0 1) P' a' b' → P' a' ∈ cbox (P a) η → P' b' ∈ cbox (P b) η → 0 < ζ → ¬ G.len P' a' b' ≤ F.len P a b + ENNReal.ofReal ζ := by
  simp only [LocalMatch, mul_one, div_one] at h
  push Not at h
  obtain ⟨P, a, b, h1, h2, h3⟩ := h
  refine ⟨P, a, b, h1, h2, fun P' a' b' h4 h5 h6 hζ h7 => absurd (h7.trans ?_) (not_le.2 (h3 P' a' b' h4 h5 h6))⟩
  gcongr
  exact le_mul_of_one_le_left bot_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))

/-- lengths `≤ cap` have a converging subsequence -/
theorem exists_len {L : ℕ → ℝ} {cap : ℝ} (h0 : ∀ k, 0 ≤ L k) (h1 : ∀ k, L k ≤ cap) : ∃ (ℓ : ℝ) (t : ℕ → ℕ), 0 ≤ ℓ ∧ StrictMono t ∧ Tendsto (fun k => L (t k)) atTop (𝓝 ℓ) := by
  obtain ⟨ℓ, hℓ, t, ht, h⟩ := isCompact_Icc.tendsto_subseq (x := L) (s := Icc 0 cap) fun k => ⟨h0 k, h1 k⟩
  exact ⟨ℓ, t, hℓ.1, ht, h⟩

/-- **From `D_k` to `T_k`.** -/
theorem match_to (hd : 2 ≤ d) (hJa : StJ19a d) (hJb : StJ19b d) (h1 : Lim ψ 1 f M φ) (h2 : Diag ψ f M D θ N) {cap η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    ∀ᶠ k in atTop, LocalMatch (D k).toExtMetric (pathMet ψ (φ k)) 1 1 0 1 cap η ζ := by
  by_contra hcon
  obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  choose P a b hP hcap hno using fun k => not_match (hbad k)
  -- approximation of the `D_k`-arms by curves of path metrics
  have hap : ∀ k : ℕ, ∃ m, N (s k) ≤ m ∧ Partner (pathMet ψ (θ (s k) m)) (P k) (a k) (b k) (1 / ((k : ℝ) + 1)) ((D (s k)).toExtMetric.len (P k) (a k) (b k) + ENNReal.ofReal (1 / ((k : ℝ) + 1))) := fun k => by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h3 := hJa hd ψ 1 f (D (s k)) (θ (s k)) (h2.row (s k)) (P k) (a k) (b k) _ _ hk hk ⟨(hP k).curve, (hP k).finite, mapsTo_univ _ _⟩
    rw [ENNReal.ofReal_one, one_mul] at h3
    obtain ⟨m, hm⟩ := ((eventually_ge_atTop (N (s k))).and h3).exists
    exact ⟨m, hm⟩
  choose m hm R c e hRc hRa hRb hRt hRl using hap
  let L : ℕ → ℝ := fun k => ((D (s k)).toExtMetric.len (P k) (a k) (b k)).toReal
  have hL : ∀ k, (D (s k)).toExtMetric.len (P k) (a k) (b k) = ENNReal.ofReal (L k) := fun k => (ENNReal.ofReal_toReal (hP k).finite).symm
  obtain ⟨ℓ, t, hℓ, ht, hlim⟩ := exists_len (L := L) (cap := max cap 0) (fun k => ENNReal.toReal_nonneg) fun k => ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ((hcap k).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have h1k : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hk1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have hl : Tendsto (fun k => L (t k) + 1 / ((t k : ℝ) + 1)) atTop (𝓝 ℓ) := by simpa using hlim.add (h1k.comp ht.tendsto_atTop)
  obtain ⟨u, Q, a', b', hu, hQ, hQl, hQa, hQb, hQt⟩ := hJb hd ψ 1 f M _ (h2.diag (s ∘ t) (m ∘ t) (hs.comp ht) fun k => hm (t k)) (cbox 0 3) (isCompact_cbox _ _)
    (fun k => R (t k)) (fun k => c (t k)) (fun k => e (t k)) _ ℓ hl fun k => by
      have h3 : (pathMet ψ (θ (s (t k)) (m (t k)))).len (R (t k)) (c (t k)) (e (t k)) ≤ ENNReal.ofReal (L (t k) + 1 / ((t k : ℝ) + 1)) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ← hL]; exact hRl (t k)
      exact ⟨⟨hRc _, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3, fun x hx => nb_shl_cbox (hk1 (t k)) (nb_mono le_rfl (image_subset_iff.2 (hP (t k)).mapsTo) (hRt _ (mem_image_of_mem _ hx)))⟩, h3⟩
  set r : ℝ := min (η / 4) (1 / 16) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
  have hr1 : r ≤ η / 4 := min_le_left _ _
  have hr2 : r ≤ 1 / 16 := min_le_right _ _
  have hut : StrictMono (t ∘ u) := ht.comp hu
  have h4 := hJa hd ψ 1 f M _ (lim_comp h1 (hs.comp hut).tendsto_atTop) Q a' b' r (ζ / 4) hr0 (by linarith) ⟨hQ.curve, hQ.finite, mapsTo_univ _ _⟩
  obtain ⟨k, ⟨S, x, y, hS, hSa, hSb, hSt, hSl⟩, hka, hkb, hkt, hk0, hkℓ⟩ := (h4.and ((eventually_cbox hQa hr0).and ((eventually_cbox hQb hr0).and ((hQt r hr0).and (((h1k.comp hut.tendsto_atTop).eventually (Iic_mem_nhds hr0)).and
    ((hlim.comp hu.tendsto_atTop).eventually (Ici_mem_nhds (show ℓ - ζ / 4 < ℓ by linarith)))))))).exists
  have hk0' : 1 / (((t (u k) : ℕ) : ℝ) + 1) ≤ r := hk0
  have hkℓ' : ℓ - ζ / 4 ≤ L (t (u k)) := hkℓ
  have hSf : (pathMet ψ (φ (s (t (u k))))).len S x y ≤ (D (s (t (u k)))).toExtMetric.len (P (t (u k))) (a (t (u k))) (b (t (u k))) + ENNReal.ofReal ζ := by
    refine hSl.trans ?_
    rw [ENNReal.ofReal_one, one_mul, hL, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hζ.le]
    refine (add_le_add_left hQl _).trans ?_
    rw [one_mul, ← ENNReal.ofReal_add hℓ (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine hno (t (u k)) S x y ⟨hS, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(hP _).finite, ENNReal.ofReal_ne_top⟩) hSf, fun w hw => ?_⟩ ?_ ?_ hζ hSf
  · have h5 := (hRt (t (u k))).trans (nb_mono hk0' (image_subset_iff.2 (hP (t (u k))).mapsTo))
    have h6 := hSt.trans ((nb_mono le_rfl (hkt.1.trans ((nb_mono le_rfl h5).trans (nb_nb r r _)))).trans (nb_nb r (r + r) _))
    exact nb_shl_buf (by linarith) (h6 (mem_image_of_mem _ hw))
  · exact mem_cbox_mono (mem_cbox_trans hSa (mem_cbox_trans (mem_cbox_symm hka) (hRa _))) (by linarith)
  · exact mem_cbox_mono (mem_cbox_trans hSb (mem_cbox_trans (mem_cbox_symm hkb) (hRb _))) (by linarith)

/-- **From `T_k` to `D_k`.** -/
theorem match_from (hd : 2 ≤ d) (hJa : StJ19a d) (hJb : StJ19b d) (h1 : Lim ψ 1 f M φ) (h2 : Diag ψ f M D θ N) {cap η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    ∀ᶠ k in atTop, LocalMatch (pathMet ψ (φ k)) (D k).toExtMetric 1 1 0 1 cap η ζ := by
  by_contra hcon
  obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  choose P a b hP hcap hno using fun k => not_match (hbad k)
  let L : ℕ → ℝ := fun k => ((pathMet ψ (φ (s k))).len (P k) (a k) (b k)).toReal
  have hL : ∀ k, (pathMet ψ (φ (s k))).len (P k) (a k) (b k) = ENNReal.ofReal (L k) := fun k => (ENNReal.ofReal_toReal (hP k).finite).symm
  obtain ⟨ℓ, t, hℓ, ht, hlim⟩ := exists_len (L := L) (cap := max cap 0) (fun k => ENNReal.toReal_nonneg) fun k => ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ((hcap k).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  obtain ⟨u, Q, a', b', hu, hQ, hQl, hQa, hQb, hQt⟩ := hJb hd ψ 1 f M _ (lim_comp h1 (hs.comp ht).tendsto_atTop) (shl 0 1) (isCompact_shl _ _)
    (fun k => P (t k)) (fun k => a (t k)) (fun k => b (t k)) _ ℓ hlim fun k => ⟨(hP (t k)).toFinCurve, (hL (t k)).le⟩
  rw [one_mul] at hQl
  set r : ℝ := min (η / 4) (1 / 16) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
  have hr1 : r ≤ η / 4 := min_le_left _ _
  have hr2 : r ≤ 1 / 16 := min_le_right _ _
  have hut : StrictMono (t ∘ u) := ht.comp hu
  -- `Q` has partners for infinitely many metrics of the `k`-th row, if `k` is large
  have hrow : ∀ᶠ k in atTop, ∃ᶠ m in atTop, Partner (pathMet ψ (θ (s (t (u k))) m)) Q a' b' r (ENNReal.ofReal (ℓ + ζ / 4)) := by
    by_contra hc
    obtain ⟨v, hv, hv'⟩ := extraction_of_frequently_atTop (not_eventually.1 hc)
    choose m hm hm' using fun k => ((not_frequently.1 (hv' k)).and (eventually_ge_atTop (N (s (t (u (v k))))))).exists
    have h3 := hJa hd ψ 1 f M _ (h2.diag (s ∘ t ∘ u ∘ v) m (hs.comp (hut.comp hv)) hm') Q a' b' r (ζ / 4) hr0 (by linarith) ⟨hQ.curve, hQ.finite, mapsTo_univ _ _⟩
    obtain ⟨k, hk⟩ := h3.exists
    refine hm k (hk.mono le_rfl ?_)
    rw [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_add hℓ (by linarith)]
    exact add_le_add_left hQl _
  obtain ⟨k, hk, hka, hkb, hkt, hkℓ⟩ := (hrow.and ((eventually_cbox hQa hr0).and ((eventually_cbox hQb hr0).and ((hQt r hr0).and
    ((hlim.comp hu.tendsto_atTop).eventually (Ici_mem_nhds (show ℓ - ζ / 4 < ℓ by linarith))))))).exists
  have hkℓ' : ℓ - ζ / 4 ≤ L (t (u k)) := hkℓ
  obtain ⟨w, hw, hw'⟩ := extraction_of_frequently_atTop hk
  choose R c e hRc hRa hRb hRt hRl using hw'
  have hQtr : tr Q a' b' ⊆ shl 0 1 := image_subset_iff.2 hQ.mapsTo
  obtain ⟨y, Z, a'', b'', -, hZ, hZl, hZa, hZb, hZt⟩ := hJb hd ψ 1 f (D (s (t (u k)))) _ (lim_comp (h2.row (s (t (u k)))) hw.tendsto_atTop) (cbox 0 3) (isCompact_cbox _ _)
    R c e _ (ℓ + ζ / 4) tendsto_const_nhds fun j => ⟨⟨hRc j, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hRl j), fun x hx => nb_shl_cbox (r := r) (by linarith) (nb_mono le_rfl hQtr (hRt j (mem_image_of_mem _ hx)))⟩, hRl j⟩
  have hZa' : Z a'' ∈ cbox (Q a') r := (isCompact_cbox _ _).isClosed.mem_of_tendsto hZa (Eventually.of_forall fun j => hRa (y j))
  have hZb' : Z b'' ∈ cbox (Q b') r := (isCompact_cbox _ _).isClosed.mem_of_tendsto hZb (Eventually.of_forall fun j => hRb (y j))
  obtain ⟨j, hj⟩ := (hZt r hr0).exists
  have h5 : tr Z a'' b'' ⊆ nb (r + (r + r)) (tr (P (t (u k))) (a (t (u k))) (b (t (u k)))) :=
    hj.1.trans ((nb_mono le_rfl ((hRt (y j)).trans ((nb_mono le_rfl hkt.1).trans (nb_nb r r _)))).trans (nb_nb r (r + r) _))
  refine hno (t (u k)) Z a'' b'' ⟨hZ.curve, hZ.finite, fun x hx => ?_⟩ ?_ ?_ hζ (hZl.trans ?_)
  · exact nb_shl_buf (by linarith) (nb_mono le_rfl (image_subset_iff.2 (hP (t (u k))).mapsTo) (h5 (mem_image_of_mem _ hx)))
  · exact mem_cbox_mono (mem_cbox_trans hZa' (mem_cbox_symm hka)) (by linarith)
  · exact mem_cbox_mono (mem_cbox_trans hZb' (mem_cbox_symm hkb)) (by linarith)
  · rw [hL, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hζ.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end AlmostSureLFPP.Lmt
