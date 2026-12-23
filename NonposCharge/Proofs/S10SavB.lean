import NonposCharge.Proofs.S10SavA
import NonposCharge.Proofs.S11FinD
import NonposCharge.Proofs.S09Cert
import NonposCharge.Defs.S10

/-!
# Proposition 10.11 (`prop:saving`), second part: one label

`Γ` is a geodesic of `D`, parametrized by length, which starts and ends outside of `C_8` of the label. `shortcut`: the arms before and after the visit of `C_2` are joined by
a path which is cheap for `E` (Step 3). `arm_saving`: if the event `𝓢_δ` does not occur, there is a saving on the arm (Step 4).
The units of the label are `sD`, `sE`, and `r = 2^{-j}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sav

variable {d : ℕ}

theorem le_intDist (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) : D (x, y) ≤ intDist D U x y :=
  edist_le_internalEDist (D.pt '' U) (D.pt x) (D.pt y)

theorem connect (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (L m : ℕ), L ≤ m →
    ∀ (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) → IsLocallyRegular D → IsLocallyRegular E →
    Certified ξ q L ⊤ η D E → ∀ (P P' : ℝ → Space d) (a b a' b' : ℝ), ShellArm D P a b → ShellArm D P' a' b' →
    ∃ s ∈ Icc a b, ∃ s' ∈ Icc a' b', E (P s, P' s') ≤ ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * (m + 20 : ℕ))) +
      ENNReal.ofReal (C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * (m + 20 : ℕ))) * (D.len P a b + D.len P' a' b') := by
  obtain ⟨C, hC, h⟩ := certificate_consequences hd hξ q
  refine ⟨C, hC, fun L m hLm η D E hη hD hE hc P P' a b a' b' hP hP' => ?_⟩
  obtain ⟨T, hT, hTc, hKT, hTA⟩ := exists_shellCover (by omega : 2 ≤ d) m
  have hlong : (2 : ℝ) ^ (5 - ((m + 20 : ℕ) : ℝ)) ≤ 7 - 3 := (level_bounds m).1.trans (by norm_num)
  have hlev : ∀ {Q : ℝ → Space d} {u v : ℝ}, ShellArm D Q u v → ∃ x : ℝ → Space d, IsLevelPath D (supD 0) Q u v 3 7 x (m + 20) := fun {Q u v} hQ => by
    obtain ⟨t₁, ht₁, h₁⟩ := hQ.lo
    obtain ⟨t₂, ht₂, h₂⟩ := hQ.hi
    exact exists_isLevelPath hD (supD_lip (by omega) 0) hQ.curve (fun t ht => shell_subset_annA (hQ.maps ht)) hQ.finite hlong ht₁ ht₂
      (h₁.trans (by norm_num)) (le_trans (by norm_num) h₂)
  obtain ⟨x, hx⟩ := hlev hP
  obtain ⟨x', hx'⟩ := hlev hP'
  have hin : ∀ {Q : ℝ → Space d} {u v : ℝ} {x : ℝ → Space d}, IsLevelPath D (supD 0) Q u v 3 7 x (m + 20) → ∀ τ ∈ Icc (3 : ℝ) 7, x τ ∈ T :=
    fun hx τ hτ => by
      obtain ⟨s, -, h1, h2, -⟩ := hx.first τ hτ
      refine hKT ((mem_shell_S11Fin (by norm_num) (by norm_num)).2 ?_)
      rw [h2, h1]; exact hτ
  obtain ⟨-, -, hjoin⟩ := h L ⊤ η D E hη hD hE hc D (Or.inl rfl) (m + 20) (by omega) le_top (supD 0) P a b 3 7 x hx
  obtain ⟨τ, hτ, τ', hτ', hle⟩ := hjoin T hT hTc (hTA.trans shell_subset_annA) D (Or.inl rfl) (supD 0) P' a' b' 3 7 x' hx' (hin hx) (hin hx')
  obtain ⟨s, hs, -, h2, -⟩ := hx.first τ hτ
  obtain ⟨s', hs', -, h2', -⟩ := hx'.first τ' hτ'
  rw [h2, h2'] at hle
  refine ⟨s, hs, s', hs', (le_intDist E _ _ _).trans (hle.trans (add_le_add le_rfl (mul_le_mul' le_rfl ?_)))⟩
  have k2 : ∀ u : ℝ≥0∞, u / ENNReal.ofReal (7 - 3) ≤ u := fun u =>
    ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)))
  exact add_le_add (k2 _) (k2 _)

theorem Geo.sub {D : ExtMetric (Space d)} {Γ : ℝ → Space d} {l : ℝ} (h : Geo D Γ l) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ l) :
    D.IsCurve Γ a b ∧ D.len Γ a b ≠ ∞ :=
  ⟨⟨hab, h.curve.2.mono (Icc_subset_Icc ha hb)⟩, by rw [h.len a b ha hab hb]; exact ENNReal.ofReal_ne_top⟩

/-- An arm of a geodesic, with its length and its time. -/
theorem geo_arm {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {Γ : ℝ → Space d} {l : ℝ} (hΓ : Geo D Γ l) (c r : PosReal) (z : Space d)
    {a b α β : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ l) (h₁ : ∃ t ∈ Icc a b, Γ t ∈ cbox z (2 * r)) (h₂ : ∃ t ∈ Icc a b, Γ t ∉ obox z (8 * r))
    (hαβ : ∀ s ∈ Icc 0 l, Γ s ∈ cbox z (8 * r) → s ∈ Icc α β) :
    ∃ a' b' : ℝ, Icc a' b' ⊆ Icc a b ∧ Icc a' b' ⊆ Icc α β ∧ ShellArm (affMet c r z D) ((affE r z).symm ∘ Γ) a' b' ∧
      (affMet c r z D).len ((affE r z).symm ∘ Γ) a' b' ≤ ENNReal.ofReal (c * (β - α)) := by
  obtain ⟨a', b', hsub, harm, -⟩ := exists_shellArm hD (hΓ.sub ha hab hb).1 (hΓ.sub ha hab hb).2 c r z h₁ h₂
  have hsub0 : Icc a' b' ⊆ Icc 0 l := hsub.trans (Icc_subset_Icc ha hb)
  have hsub' : Icc a' b' ⊆ Icc α β := fun s hs => by
    refine hαβ s (hsub0 hs) ?_
    have h3 := affE_mem_cbox (r := r) (z := z).2 (harm.maps hs).1
    rwa [Function.comp_apply, Equiv.apply_symm_apply] at h3
  have hab' := harm.curve.1
  have hcomp : affE r z ∘ ((affE r z).symm ∘ Γ) = Γ := funext fun t => (affE r z).apply_symm_apply (Γ t)
  refine ⟨a', b', hsub, hsub', harm, ?_⟩
  rw [affMet_len, hcomp, hΓ.len a' b' (hsub0 (left_mem_Icc.2 hab')).1 hab' (hsub0 (right_mem_Icc.2 hab')).2, ← ENNReal.ofReal_mul c.2.le]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ c.2.le)
  linarith [(hsub' (left_mem_Icc.2 hab')).1, (hsub' (right_mem_Icc.2 hab')).2]

theorem shortcut (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (L m : ℕ), L ≤ m →
    ∀ (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)) (sD sE r : PosReal) (z : Space d), (∀ l, Continuous (η l)) → IsLocallyRegular D →
    IsLocallyRegular E → Certified ξ q L ⊤ η (affMet sD⁻¹ r z D) (affMet sE⁻¹ r z E) → ∀ (Γ : ℝ → Space d) (l : ℝ), Geo D Γ l →
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ l → Γ u ∈ cbox z (2 * r) → Γ v ∈ cbox z (2 * r) → Γ 0 ∉ obox z (8 * r) → Γ l ∉ obox z (8 * r) →
    ∀ α β : ℝ, (∀ s ∈ Icc 0 l, Γ s ∈ cbox z (8 * r) → s ∈ Icc α β) →
    ∃ s s' : ℝ, 0 ≤ s ∧ α ≤ s ∧ s ≤ u ∧ v ≤ s' ∧ s' ≤ β ∧ s' ≤ l ∧ E (Γ s, Γ s') ≤ ENNReal.ofReal (sE * ((2 : ℝ) ^ ((L : ℝ) * (m + 20 : ℕ)) +
      C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * (m + 20 : ℕ)) * (2 * (β - α) / sD))) := by
  obtain ⟨C, hC, h⟩ := connect hd hξ q
  refine ⟨C, hC, fun L m hLm η D E sD sE r z hη hD hE hc Γ l hΓ u v hu huv hv hΓu hΓv hΓ0 hΓl α β hαβ => ?_⟩
  obtain ⟨a, b, hs1, hs2, harm, hlen⟩ := geo_arm hD hΓ sD⁻¹ r z le_rfl hu (huv.trans hv) ⟨u, right_mem_Icc.2 hu, hΓu⟩ ⟨0, left_mem_Icc.2 hu, hΓ0⟩ hαβ
  obtain ⟨a', b', hs1', hs2', harm', hlen'⟩ := geo_arm hD hΓ sD⁻¹ r z (hu.trans huv) hv le_rfl ⟨v, left_mem_Icc.2 hv, hΓv⟩
    ⟨l, right_mem_Icc.2 hv, hΓl⟩ hαβ
  obtain ⟨s, hs, s', hs', hle⟩ := h L m hLm η _ _ hη (affMet_isLocallyRegular hD _ _ z) (affMet_isLocallyRegular hE _ _ z) hc _ _ a b a' b' harm harm'
  refine ⟨s, s', (hs1 hs).1, (hs2 hs).1, (hs1 hs).2, (hs1' hs').1, (hs2' hs').2, (hs1' hs').2, ?_⟩
  have hα : 0 ≤ β - α := by linarith [(hs2 hs).1, (hs2 hs).2]
  have hsD : (0 : ℝ) < sD := sD.2
  have hinv : ((sD⁻¹ : PosReal) : ℝ) = (sD : ℝ)⁻¹ := rfl
  have hinv' : ((sE⁻¹ : PosReal) : ℝ) = (sE : ℝ)⁻¹ := rfl
  have h2 : ∀ x : ℝ, (0 : ℝ) < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have he : 0 ≤ C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * (m + 20 : ℕ)) := mul_nonneg (by positivity) (h2 _).le
  have h3 := hle.trans (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add hlen hlen')))
  have hT : 0 ≤ ((sD⁻¹ : PosReal) : ℝ) * (β - α) := mul_nonneg (sD⁻¹).2.le hα
  rw [← ENNReal.ofReal_add hT hT, ← ENNReal.ofReal_mul he, ← ENNReal.ofReal_add (h2 _).le (mul_nonneg he (add_nonneg hT hT))] at h3
  simp only [Function.comp_apply] at h3
  rw [affMet_apply, ← affE_apply, ← affE_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
  have h4 := mul_le_mul' (le_refl (ENNReal.ofReal sE)) h3
  rw [← mul_assoc, ← ENNReal.ofReal_mul sE.2.le, hinv', mul_inv_cancel₀ sE.2.ne', ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul sE.2.le, hinv] at h4
  refine h4.trans_eq ?_
  congr 3
  ring

theorem arm_saving {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) {sD sE r : PosReal} {z : Space d} {Γ : ℝ → Space d} {l : ℝ} (hΓ : Geo D Γ l)
    {u : ℝ} (hu : 0 ≤ u) (hul : u ≤ l) (hΓu : Γ u ∈ cbox z (2 * r)) (hΓ0 : Γ 0 ∉ obox z (8 * r)) {α β : ℝ}
    (hαβ : ∀ s ∈ Icc 0 l, Γ s ∈ cbox z (8 * r) → s ∈ Icc α β) {AQ ϱ c₀ δ : ℝ} (hc₀ : 0 < c₀) (hϱ : (sE : ℝ) = ϱ * sD)
    (hT : β - α ≤ AQ * sD) (hNS : ¬ NoSaving AQ ϱ c₀ δ (affMet sD⁻¹ r z D) (affMet sE⁻¹ r z E)) :
    ∃ s s' : ℝ, 0 ≤ s ∧ α ≤ s ∧ s ≤ s' ∧ s' ≤ u ∧ E (Γ s, Γ s') + ENNReal.ofReal (δ * sD) ≤ ENNReal.ofReal (c₀ * (s' - s)) := by
  have hr : (0 : ℝ) < r := r.2
  have hsD : (0 : ℝ) < sD := sD.2
  have hsE : (0 : ℝ) < sE := sE.2
  have hϱ0 : 0 < ϱ := pos_of_mul_pos_left (hϱ ▸ hsE) hsD.le
  obtain ⟨a, ha, b, hb, hab, hin, hends⟩ := exists_arm (P := Γ) (u := 0) (v := u) (continuousOn_of_isCurve hD (hΓ.sub le_rfl hu hul).1) z
    (r₁ := 4 * r) (r₂ := 8 * r) (by positivity) (by linarith) ⟨u, right_mem_Icc.2 hu, fun i => (hΓu i).trans (by linarith)⟩
    ⟨0, left_mem_Icc.2 hu, hΓ0⟩
  have hsub : Icc a b ⊆ Icc 0 l := Icc_subset_Icc ha.1 (hb.2.trans hul)
  have hα : ∀ s ∈ Icc a b, s ∈ Icc α β := fun s hs => hαβ s (hsub hs) (hin s hs).1
  have key : ∀ σ : ℝ → ℝ, (∀ x y, |σ x - σ y| = |x - y|) → MapsTo σ (Icc a b) (Icc a b) → Γ (σ a) ∈ lsph z (4 * r) → Γ (σ b) ∈ lsph z (8 * r) →
      ∃ s ∈ Icc a b, ∃ s' ∈ Icc a b, E (Γ s, Γ s') + ENNReal.ofReal (δ * sD) ≤ ENNReal.ofReal (c₀ * |s - s'|) := by
    intro σ hσ hσm h4 h8
    by_contra hcon
    set Q : ℝ → Space d := (affE r z).symm ∘ (Γ ∘ σ) with hQ
    have hcomp : affE r z ∘ Q = Γ ∘ σ := funext fun t => (affE r z).apply_symm_apply _
    have hQt : ∀ t, affE r z (Q t) = Γ (σ t) := fun t => congrFun hcomp t
    have hlip : LipschitzOnWith 1 (D.pt ∘ (Γ ∘ σ)) (Icc a b) := lip_iff.2 fun s hs s' hs' => by
      rw [← hσ s s']; exact hΓ.dist_le (hsub (hσm hs)) (hsub (hσm hs'))
    have hlen : ∀ s s' : ℝ, a ≤ s → s ≤ s' → s' ≤ b → (affMet sD⁻¹ r z D).len Q s s' ≤ ENNReal.ofReal ((sD : ℝ)⁻¹ * (s' - s)) := fun s s' h1 _ h3 => by
      rw [affMet_len, hcomp, ENNReal.ofReal_mul (inv_nonneg.2 hsD.le)]
      exact mul_le_mul' le_rfl (len_le_of_lip (hlip.mono (Icc_subset_Icc h1 h3)))
    refine hNS ⟨Q, a, b, affMet_isCurve ?_, fun t ht => ?_, ⟨?_, fun h => h4.2 ?_⟩, ⟨?_, fun h => h8.2 ?_⟩, ?_, fun s s' h1 h2 h3 => ?_⟩
    · rw [hcomp]; exact ⟨hab.le, hlip.continuousOn⟩
    · have h := hin _ (hσm ht)
      rw [← hQt t] at h
      exact ⟨affE_mem_cbox.1 h.1, fun h' => h.2 (affE_mem_obox.2 h')⟩
    · rw [← affE_mem_cbox (r := r) (z := z), hQt]; exact h4.1
    · rw [← hQt]; exact affE_mem_obox.2 h
    · rw [← affE_mem_cbox (r := r) (z := z), hQt]; exact h8.1
    · rw [← hQt]; exact affE_mem_obox.2 h
    · refine (hlen a b le_rfl hab.le le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [inv_mul_le_iff₀ hsD, mul_comm]
      linarith [(hα a (left_mem_Icc.2 hab.le)).1, (hα b (right_mem_Icc.2 hab.le)).2]
    · by_contra hle
      have hs : s ∈ Icc a b := ⟨h1, h2.trans h3⟩
      have hs' : s' ∈ Icc a b := ⟨h1.trans h2, h3⟩
      refine hcon ⟨σ s, hσm hs, σ s', hσm hs', ?_⟩
      rw [hσ, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2)]
      have h5 := (add_le_add (mul_le_mul' (le_refl (ENNReal.ofReal ϱ)) (le_intDist (affMet sE⁻¹ r z E) ringU (Q s) (Q s'))) le_rfl).trans
        ((not_lt.1 hle).trans (mul_le_mul' le_rfl (hlen s s' h1 h2 h3)))
      rw [affMet_apply, ← affE_apply, ← affE_apply, hQt, hQt, ← mul_assoc, ← ENNReal.ofReal_mul hϱ0.le, ← ENNReal.ofReal_mul hc₀.le] at h5
      have h6 := mul_le_mul' (le_refl (ENNReal.ofReal sD)) h5
      have e1 : (sD : ℝ) * (ϱ * ((sE⁻¹ : PosReal) : ℝ)) = 1 := by
        change (sD : ℝ) * (ϱ * (sE : ℝ)⁻¹) = 1
        rw [hϱ]; field_simp
      have e2 : (sD : ℝ) * (c₀ * ((sD : ℝ)⁻¹ * (s' - s))) = c₀ * (s' - s) := by field_simp
      rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hsD.le, e1, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hsD.le, ← ENNReal.ofReal_mul hsD.le,
        e2, mul_comm (sD : ℝ) δ] at h6
      exact h6
  obtain ⟨s, hs, s', hs', hle⟩ : ∃ s ∈ Icc a b, ∃ s' ∈ Icc a b, E (Γ s, Γ s') + ENNReal.ofReal (δ * sD) ≤ ENNReal.ofReal (c₀ * |s - s'|) := by
    rcases hends with ⟨h4, h8⟩ | ⟨h8, h4⟩
    · exact key id (fun _ _ => rfl) (mapsTo_id _) h4 h8
    · refine key (fun t => a + b - t) (fun x y => by rw [abs_sub_comm x y]; congr 1; ring) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) ?_ ?_
      · simpa using h4
      · simpa using h8
  rcases le_total s s' with h1 | h1
  · refine ⟨s, s', (hsub hs).1, (hα s hs).1, h1, hs'.2.trans hb.2, ?_⟩
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)] at hle
  · refine ⟨s', s, (hsub hs').1, (hα s' hs').1, h1, hs.2.trans hb.2, ?_⟩
    rwa [abs_of_nonneg (sub_nonneg.2 h1), E.comm] at hle

end NonposCharge.Proofs.Sav
