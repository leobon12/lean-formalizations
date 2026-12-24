import AlmostSureLFPP.CtrChain

/-!
# Step J4 (one contraction step): `StJ1c d → StJ3 d → StJ4 d`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (cbox_symm cbox_trans cbox_le self_mem_cbox)
open scoped ENNReal

namespace AlmostSureLFPP.Ctr
variable {d : ℕ}

/-- the part of `P` which is far from both ends -/
theorem exists_middle {P : ℝ → Space d} {L r₁ : ℝ} (hL : 0 ≤ L) (hr₁ : 0 < r₁) (hP : ContinuousOn P (Icc 0 L)) (hfar : P L ∉ cbox (P 0) (1000 * r₁)) :
    ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ L ∧ P α ∈ cbox (P 0) (200 * r₁) ∧ P β ∈ cbox (P L) (200 * r₁) ∧ P β ∉ cbox (P α) (10 * r₁) ∧
      ∀ t ∈ Icc α β, P t ∉ obox (P 0) (200 * r₁) ∧ P t ∉ obox (P L) (200 * r₁) := by
  have hcl : ∀ x : Space d, IsClosed (cbox x (200 * r₁)) := fun x => HigherDimLFPP.DGZ.isClosed_cbox _ _
  obtain ⟨β, hβ, hβ1, hβ2⟩ := Bind.exists_first hP (hcl (P L)) ⟨L, right_mem_Icc.2 hL, self_mem_cbox _ (by positivity)⟩
  have hP' : ContinuousOn P (Icc 0 β) := hP.mono (Icc_subset_Icc le_rfl hβ.2)
  obtain ⟨α, hα, hα1, hα2⟩ := Bind.exists_last hP' (hcl (P 0)) ⟨0, left_mem_Icc.2 hβ.1, self_mem_cbox _ (by positivity)⟩
  have hne : P β ∉ cbox (P α) (10 * r₁) := fun h => hfar (cbox_le (cbox_trans (cbox_trans (cbox_symm hβ1) h) hα1) (by linarith))
  have hlt : α < β := lt_of_le_of_ne hα.2 fun h => hne (by rw [h]; exact self_mem_cbox _ (by positivity))
  have hc : ContinuousOn P (Icc α β) := hP'.mono (Icc_subset_Icc hα.1 le_rfl)
  have hop : ∀ x : Space d, IsClosed (obox x (200 * r₁))ᶜ := fun x => (HigherDimLFPP.DGZ.isOpen_obox _ _).isClosed_compl
  have h1 := Bind.mapsTo_Icc_of_Ioo hlt hc (hop (P 0)) fun t ht h => hα2 t ⟨ht.1, ht.2.le⟩ fun i => (h i).le
  have h2 := Bind.mapsTo_Icc_of_Ioo hlt hc (hop (P L)) fun t ht h => hβ2 t ⟨hα.1.trans ht.1.le, ht.2⟩ fun i => (h i).le
  exact ⟨α, β, hα.1, hlt, hβ.2, hα1, hβ1, hne, fun t ht => ⟨h1 ht, h2 ht⟩⟩

/-- the crossings in the order of time -/
theorem exists_order {n : ℕ} (a : Fin (n + 1) → ℝ) : ∃ g : ℕ → Fin (n + 1), (∀ k < n, a (g k) ≤ a (g (k + 1))) ∧ (∀ j ≤ n, ∀ k ≤ n, j ≠ k → g j ≠ g k) ∧
    ∀ f : Fin (n + 1) → ℝ, ∑ k ∈ Finset.range (n + 1), f (g k) = ∑ k, f k := by
  have hv : ∀ k (hk : k ≤ n), Fin.ofNat (n + 1) k = ⟨k, by omega⟩ := fun k hk => Fin.ext (Nat.mod_eq_of_lt (by omega))
  refine ⟨fun k => Tuple.sort a (Fin.ofNat (n + 1) k), fun k hk => ?_, fun j hj k hk hjk h => ?_, fun f => ?_⟩
  · refine Tuple.monotone_sort a ?_
    rw [hv k hk.le, hv (k + 1) hk]
    exact Fin.mk_le_mk.2 (by omega)
  · have h1 := (Tuple.sort a).injective h
    rw [hv j hj, hv k hk] at h1
    exact hjk (Fin.mk.inj_iff.1 h1)
  · rw [Finset.sum_range, ← Equiv.sum_comp (Tuple.sort a) f]
    exact Finset.sum_congr rfl fun k _ => by dsimp only; rw [hv k (by omega)]

/-- the total is a convex combination, and the share `V` of the crossings is at least `λT` -/
theorem factor_le {Cs κ T V l : ℝ} (hV : l * T ≤ V) (hVT : V ≤ T) (hT : 0 ≤ T) : Cs * (T - V) + κ * V ≤ max ((1 - l) * Cs + l * κ) κ * T := by
  rcases le_total Cs κ with h | h
  · calc _ ≤ κ * T := by nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.2 hVT)]
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · calc _ ≤ ((1 - l) * Cs + l * κ) * T := by nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.2 hV)]
      _ ≤ _ := by gcongr; exact le_max_left _ _

/-- **J4 (one contraction step)** from the chain form of J1 and from J3 -/
theorem main_of (h1c : Skel.StJ1c d) (h3 : Skel.StJ3 d) : Skel.StJ4 d := by
  intro hd F G hF hG S P L hL hP hpar m H τ A₁ r₀ r₁ K η ζ C Cs δ N Rad hm hmH hτ hA₁ hτA hr₀ hRad hS hK hη hη' hζ hC hCs hN hδ hδ' hpart hroot
  have hH : 0 < H := by linarith
  have hr₁ : 0 < r₁ := by
    by_contra h
    have h0 : ∀ x y : Space d, x ∉ obox y (200 * r₁) := fun x y h' => by have := (abs_nonneg _).trans_lt (h' ⟨0, hd⟩); linarith
    obtain ⟨z, r, hr, -⟩ := hroot 0 (left_mem_Icc.2 hL) (h0 _ _) (h0 _ _)
    linarith [(hRad r hr).1, (hRad r hr).2]
  have hcont : ContinuousOn P (Icc 0 L) := hF P 0 L hP.curve hP.finite
  by_cases hfar : P L ∈ cbox (P 0) (1000 * r₁)
  · refine ⟨fun _ => P 0, 0, 0, ⟨le_rfl, continuousOn_const⟩, self_mem_cbox _ (by positivity), cbox_symm hfar, ?_, by simp⟩
    rintro _ ⟨_, -, rfl⟩
    exact ⟨P 0, mem_image_of_mem P (left_mem_Icc.2 hL), self_mem_cbox _ (by positivity)⟩
  obtain ⟨α, β, hα, hαβ, hβ, hα1, hβ1, hne, hmid⟩ := exists_middle hL hr₁ hcont hfar
  obtain ⟨n, z, r, s, a, b, hk, hdis, hsum⟩ := h3 hd F hF S P L hL hP hpar m H τ A₁ r₁ Rad hm hH hτ hA₁ hτA (fun r hr => ⟨hr₀.trans_le (hRad r hr).1, (hRad r hr).2⟩) hS α β hα hαβ.le hβ hne hmid
    (fun z r s => Root F P L m H τ A₁ z r s ∧ Root4 F G H K η ζ C N z r s) (fun _ _ _ h => h.1) (fun t ht => by
      obtain ⟨z, r, hr, s, h1, h2, h3⟩ := hroot t ⟨hα.trans ht.1, ht.2.trans hβ⟩ (hmid t ht).1 (hmid t ht).2
      exact ⟨z, r, hr, s, ⟨h1, h2⟩, h3⟩)
  have hl0 : 0 < m / (2 * H) := by positivity
  rcases n with _ | n
  · simp at hsum
    nlinarith [mul_pos hl0 (sub_pos.2 hαβ)]
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_order a
  have har := fun k => arm_facts (hk k).2.2.2.2.2.2
  have hord : ∀ k < n, b (g k) ≤ a (g (k + 1)) := by
    intro k hkn
    by_contra h
    have hx := (har (g k)).1 (a (g (k + 1))) ⟨hg1 k hkn, (not_le.1 h).le⟩
    have hy := (har (g (k + 1))).1 (a (g (k + 1))) (left_mem_Icc.2 (hk _).2.2.2.1)
    have hp : ∀ i, 0 < r i := fun i => hr₀.trans_le (hRad _ (hk i).1).1
    exact disjoint_left.1 (hdis (hg2 k hkn.le (k + 1) hkn (by omega))) (cbox_le hx.1 (by linarith [hp (g k)])) (cbox_le hy.1 (by linarith [hp (g (k + 1))]))
  set κ : ℝ := (1 + ζ * (1 + 1 / m)) * K with hκ
  have hκ0 : 0 < κ := by positivity
  set M : ℝ := max ((1 - m / (2 * H)) * Cs + m / (2 * H) * κ) κ with hM
  have hM0 : 0 < M := hκ0.trans_le (le_max_right _ _)
  have hL0 : 0 < L := by linarith
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set ε : ℝ := 2 * C / N * (M * L) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨Q, u, v, hQ, hu, hv, hQt, hQl⟩ := assemble hd h1c hG (P := P) (L := L) (n := n) (N := N) (z := fun k => z (g k)) (r := fun k => r (g k)) (a := fun k => a (g k)) (b := fun k => b (g k))
    (α := α) (β := β) (r₀ := r₀) (r₁ := r₁) (η := η) (δ := δ) (C := C) (Cs := Cs) (κ := κ) (ε := ε) hN hC hε0 hκ0 hCs hη hη' hr₀ hδ' hα hβ (fun k _ => hRad _ (hk _).1) (fun k _ => (hk _).2.2.2.1)
    (hk _).2.2.1 (hk _).2.2.2.2.1 hord
    (fun k _ => ⟨(har _).1 _ (left_mem_Icc.2 (hk _).2.2.2.1), (har _).1 _ (right_mem_Icc.2 (hk _).2.2.2.1), (har _).2.1, (har _).2.2⟩)
    (fun j hj k hk' hjk => hdis (hg2 j hj k hk' hjk)) (fun k _ => (hk _).2.1.2.junction)
    (fun k _ => cross_partner hm hζ hK hpar (hk _).2.1.1 (hk _).2.1.2 (hα.trans (hk _).2.2.1) (hk _).2.2.2.1 ((hk _).2.2.2.2.1.trans hβ) (hk _).2.2.2.2.2.1 (hk _).2.2.2.2.2.2) hpart
  refine ⟨Q, u, v, hQ, cbox_le (cbox_trans hu hα1) (by linarith), cbox_le (cbox_trans hv hβ1) (by linarith), hQt.trans (nb_mono (by linarith) Subset.rfl), hQl.trans ?_⟩
  set V : ℝ := ∑ k ∈ Finset.range (n + 1), (b (g k) - a (g k)) with hV
  have hV1 : m / (2 * H) * (β - α) ≤ V := by rw [hV, hg3 fun k => b k - a k]; exact hsum
  have hV2 : V ≤ β - α := by
    have h1 := sum_gap n α β (fun k => a (g k)) fun k => b (g k)
    have h2 : 0 ≤ ∑ k ∈ Finset.range (n + 2), (hi n β (fun k => a (g k)) k - lo α (fun k => b (g k)) k) := by
      refine Finset.sum_nonneg fun k hk' => sub_nonneg.2 ?_
      have hk'' : k < n + 2 := Finset.mem_range.1 hk'
      rcases k with _ | k
      · simpa [hi, lo] using (hk (g 0)).2.2.1
      · rcases Nat.lt_or_ge k n with h | h
        · simpa [hi, lo, Nat.succ_le_iff.2 h] using hord k h
        · simpa [hi, lo, show ¬ k + 1 ≤ n by omega] using (hk (g k)).2.2.2.2.1
    linarith
  have hfac : Cs * (β - α - V) + κ * V ≤ M * L :=
    (factor_le hV1 hV2 (sub_nonneg.2 hαβ.le)).trans (mul_le_mul_of_nonneg_left (by linarith) hM0.le)
  rw [← ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ ENNReal.ofReal ((1 + 2 * C / N) * (M * L)) + ENNReal.ofReal ε := by gcongr
    _ = ENNReal.ofReal ((1 + 4 * C / N) * M * L) := by
      rw [← ENNReal.ofReal_add (by positivity) hε0.le, hε]
      congr 1; ring

end AlmostSureLFPP.Ctr
