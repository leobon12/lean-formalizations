import AlmostSureLFPP.CptRow
import AlmostSureLFPP.SkelChB2
import NonposCharge.Proofs.S16Chn

/-!
# Step C8: the certificates (S5) and the bounds (S6) for the limits of rows

* `core`: scale data with `κ^D_j = 2^{χj}`, `κ^E_j/2^{χj} ∈ [C₃⁻¹,C₃]` such that almost surely `D = D̄(W)`, `C⁻¹D ≤ E ≤ CD` satisfy (S5) and (S6). (`Sys14.cert_pair`, `Sys14.bounds_pair` for `(D₀,D₀)`, `D₀` the limit metric of the library; `D̄ = c D̄₀` by uniqueness; `cert_transfer`.)
* `main : Rws.StC6 d → Skel.StB6 d → Rws.StC8 d`, the statement C8; `main_c`: with `Skel.StB6c` (B6 with `IsCh`) in the place of `Skel.StB6`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cpt
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

open S10Can S10Lim Sys14

section Core
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

omit [NeZero d] in
theorem le_smul {B B₀ : ExtMetric (Space d)} {c : PosReal} (h : B = smulMet c B₀) : Le B c B₀ ∧ Le B₀ (c : ℝ)⁻¹ B := by
  have hc : (0 : ℝ) < c := c.2
  subst h
  refine ⟨fun x y => (smulMet_apply c B₀ x y).le, fun x y => ?_⟩
  rw [smulMet_apply, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hc).le, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

theorem core (hd : 3 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (hq : charge K ψ ≤ 0) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongExpMetric ψ (charge K ψ) D) (S : Setup K P) {C C₃ : ℝ} (hC : 1 ≤ C) (hC₃ : 1 ≤ C₃)
    {O : Type*} (A : ScaleData d O) (hk : ∀ ω b, A.kD b ω = twoPow (chi K ψ * b) ∧ (A.kE b ω : ℝ) ≤ C₃ * twoPow (chi K ψ * b) ∧ (twoPow (chi K ψ * b) : ℝ) ≤ C₃ * A.kE b ω)
    (hl : ∀ B : Noise d → ExtMetric (Space d), IsBar S D B → ∀ ω, ∀ᵐ p ∂A.law ω, p.2.1 = B p.1 ∧ Le p.2.2 C p.2.1 ∧ Le p.2.1 C p.2.2) : S5 K ψ A ∧ S6 K ψ A := by
  obtain ⟨-, D₀, -, hD₀, -⟩ := S16Chn.exists_limit_metD hd K hψ hq
  obtain ⟨B, hB⟩ := exists_bar hd hψ hD S
  obtain ⟨B₀, hB₀⟩ := exists_bar hd hψ hD₀.1 S
  obtain ⟨c, hc⟩ := S14Unq.ae_bar_eq hd hψ hq hD hD₀ S
  have hG' : ∀ᵐ w ∂noiseLaw S, B w = smulMet c (B₀ w) := by
    filter_upwards [hc, hB.ae_eq, hB₀.ae_eq] with w h1 h2 h3
    rw [h2, h3, h1]
  have hc0 : (0 : ℝ) < c := c.2
  obtain ⟨N, hN⟩ := exists_nat_ge (max (max 1 (c : ℝ)⁻¹) (max (C₃ * ((c : ℝ)⁻¹ * C)) (C₃ * (C * c))))
  have n1 : (1 : ℝ) ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have n2 : (c : ℝ)⁻¹ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have n3 : C₃ * ((c : ℝ)⁻¹ * C) ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have n4 : C₃ * (C * c) ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN1 : 1 ≤ N := by exact_mod_cast n1
  have h3 : 0 ≤ C₃ := by linarith
  -- comparison of the labels with those of `D₀`
  have key : ∀ (ω : O) (b : ℕ) (f : ℕ → Space d → ℝ) (p : Triple d), (p.2.1 = B p.1 ∧ Le p.2.2 C p.2.1 ∧ Le p.2.1 C p.2.2) → B p.1 = smulMet c (B₀ p.1) →
      Le (labelMet ψ (fun j => twoPow (chi K ψ * j)) f (B₀ p.1) 0 b) N (labelMet ψ (A.kD · ω) f p.2.1 0 b) ∧
      Le (labelMet ψ (fun j => twoPow (chi K ψ * j)) f (B₀ p.1) 0 b) N (labelMet ψ (A.kE · ω) f p.2.2 0 b) ∧
      Le (labelMet ψ (A.kE · ω) f p.2.2 0 b) N (labelMet ψ (fun j => twoPow (chi K ψ * j)) f (B₀ p.1) 0 b) := by
    rintro ω b f p ⟨g1, g2, g3⟩ g4
    obtain ⟨e1, e2⟩ := le_smul (g1.trans g4)
    obtain ⟨k1, k2, k3⟩ := hk ω b
    refine ⟨(label_le zero_le_one e2 f 0 b (by rw [one_mul, k1])).mono (by rwa [one_mul]), (label_le h3 (e2.trans g3 (inv_pos.2 hc0).le) f 0 b k2).mono n3, (label_le h3 (g2.trans e1 (by linarith)) f 0 b k3).mono n4⟩
  constructor
  · intro p₀ hp₀
    obtain ⟨L, hL⟩ := cert_pair hd hψ hq hD₀.1 hD₀ hB₀ hB₀ hp₀
    refine ⟨L * N + L + N, fun ω V b => ?_⟩
    exact law_le S V.1 V.2 (fun f w => LabelCertified ψ (charge K ψ) (fun j => twoPow (chi K ψ * j)) (fun j => twoPow (chi K ψ * j)) f (B₀ w) (B₀ w) L ⊤ 0 b)
      (fun f p => LabelCertified ψ (charge K ψ) (A.kD · ω) (A.kE · ω) f p.2.1 p.2.2 (L * N + L + N) ⊤ 0 b) (hl B hB ω) hG'
      (fun f p g1 g2 g3 => let ⟨u1, u2, u3⟩ := key ω b f p g1 g2; cert_transfer hN1 g3 u1 u2 u3) (hL b)
  · obtain ⟨Cs, hCs, h⟩ := bounds_pair hd hψ hq hD₀.1 hD₀ hB₀ hB₀
    refine ⟨Cs, hCs, fun K' hK' => ?_⟩
    obtain ⟨C₁, hC₁, h⟩ := h K' hK'
    refine ⟨C₁ * N, by positivity, fun ω V b J hJ => ?_⟩
    have h4 : ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(K' * J))) ≤ ENNReal.ofReal (C₁ * N * (2 : ℝ) ^ (-(K' * J))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₁.le n1) (Real.rpow_nonneg zero_le_two _))
    refine (law_le S V.1 V.2 (fun f w => ∀ l : ℕ, J ≤ l → FieldReg ψ (Cs * √K') (labelEta f 0 b) l ∧ ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
        ENNReal.ofReal (C₁⁻¹ * uFun ψ (charge K ψ) (labelEta f 0 b) l x) ≤ labelMet ψ (fun j => twoPow (chi K ψ * j)) f (B₀ w) 0 b (x, y) ∧
          ENNReal.ofReal (C₁⁻¹ * uFun ψ (charge K ψ) (labelEta f 0 b) l x) ≤ labelMet ψ (fun j => twoPow (chi K ψ * j)) f (B₀ w) 0 b (x, y))
      (fun f p => ∀ l : ℕ, J ≤ l → FieldReg ψ (Cs * √K') (labelEta f 0 b) l ∧ ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
        ENNReal.ofReal ((C₁ * N)⁻¹ * uFun ψ (charge K ψ) (labelEta f 0 b) l x) ≤ labelMet ψ (A.kD · ω) f p.2.1 0 b (x, y) ∧
          ENNReal.ofReal ((C₁ * N)⁻¹ * uFun ψ (charge K ψ) (labelEta f 0 b) l x) ≤ labelMet ψ (A.kE · ω) f p.2.2 0 b (x, y)) (hl B hB ω) hG' (fun f p g1 g2 g3 l hl' => ?_) (h b J hJ)).trans h4
    obtain ⟨u1, u2, -⟩ := key ω b f p g1 g2
    refine ⟨(g3 l hl').1, fun x hx y hy => ?_⟩
    have h5 := ((g3 l hl').2 x hx y hy).1
    refine ⟨lower_le hN1 hC₁ (uFun_nonneg _ _ _ _ _) (h5.trans ?_) le_rfl, lower_le hN1 hC₁ (uFun_nonneg _ _ _ _ _) (h5.trans ?_) le_rfl⟩
    · simpa only [ENNReal.ofReal_natCast] using u1 x y
    · simpa only [ENNReal.ofReal_natCast] using u2 x y

end Core

/-! ### The theorem -/

omit [NeZero d] in
theorem strong_of (hd : 3 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) : IsStrongExpMetric ψ q D := by
  cases hD with
  | plane _ _ => omega
  | higher _ _ h => exact h.strong

/-- (S5) and (S6) for any scale data whose points are limits of rows in the sense of `Rws.rowSet` -/
theorem of_rows (h6 : Rws.StC6 d) (hB6 : StB6c d) (hd : 3 ≤ d) (K : NoiseKernel d) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (s : ℝ), 0 < ψ → IsCh d ψ q → q ≤ 0 → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → IsNormalized s D → ∀ Λ : ℝ, 1 ≤ Λ →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setup K P) (hS : HasJointSharpField S) (θ : Bool) (o : ℕ → Option (Mollifier d)) (ρ v : ℕ → ℝ),
      (wld S hd hS θ).Seq o ψ (fun n => (wld S hd hS θ).med (o n) ψ s) D Λ p₀ ρ v →
      ∀ {O : Type} (A : ScaleData d O) (ι : O → Env d), (∀ ω, ι ω ∈ Rws.rowSet S θ ψ D o (fun n => (wld S hd hS θ).med (o n) ψ s) ρ v) → (∀ j ω, A.kD j ω = (ι ω).1 j) → (∀ j ω, A.kE j ω = (ι ω).2.1 j) →
        (∀ ω, A.law ω = ((ι ω).2.2 0).toMeasure.map fmap) → S5 K ψ A ∧ S6 K ψ A := by
  obtain ⟨p₆, hp₆, h6⟩ := h6 hd K
  obtain ⟨p₁, hp₁, h1⟩ := hB6 (by omega) none
  obtain ⟨p₂, hp₂, h2⟩ := hB6 (by omega) (some K)
  refine ⟨min p₆ (min (1 / 4) (min p₁ p₂)), by positivity, fun ψ q D s hψ hc hq hD hs hs' hDN Λ hΛ Ω _ P _ S hS θ o ρ v hSeq O A ι hι hkD hkE hlaw => ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  have q1 := min_le_left p₆ (min (1 / 4) (min p₁ p₂))
  have q2 := (min_le_right p₆ (min (1 / 4) (min p₁ p₂))).trans (min_le_left _ _)
  have q3 := ((min_le_right p₆ (min (1 / 4) (min p₁ p₂))).trans (min_le_right _ _)).trans (min_le_left _ _)
  have q4 := ((min_le_right p₆ (min (1 / 4) (min p₁ p₂))).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨C, hC, h6⟩ := h6 ψ q D s hψ hc hq hD hs hs' hDN Λ hΛ
  have h6 := (h6 P S hS θ o ρ v (hSeq.mono hΛ0 q1)).2
  have hch : charge K ψ = q := by
    rcases hc with h | h
    · exact h.2 K
    · omega
  -- B6 for this world
  obtain ⟨C₀, γ, hC₀, hγ, H⟩ : ∃ C₀ γ : ℝ, 1 ≤ C₀ ∧ 0 < γ ∧ Six (wld S hd hS θ) ψ q D Λ (min p₆ (min (1 / 4) (min p₁ p₂))) C₀ γ := by
    cases θ with
    | true =>
      obtain ⟨C₀, γ, hC₀, hγ, h⟩ := h1 ψ q D hc hD Λ hΛ
      refine ⟨C₀, γ, hC₀, hγ, fun M hM => ?_⟩
      obtain ⟨C, v₁, m₀, hC, hv₁, h⟩ := h 4 M (by norm_num) hM
      exact ⟨C, v₁, m₀, hC, hv₁, fun o ρ₀ a v hF => h P (wld S hd hS true) rfl o ρ₀ a v (hF.mono hΛ0 le_rfl q3 le_rfl)⟩
    | false =>
      obtain ⟨C₀, γ, hC₀, hγ, h⟩ := h2 ψ q D hc hD Λ hΛ
      refine ⟨C₀, γ, hC₀, hγ, fun M hM => ?_⟩
      obtain ⟨C, v₁, m₀, hC, hv₁, h⟩ := h 4 M (by norm_num) hM
      exact ⟨C, v₁, m₀, hC, hv₁, fun o ρ₀ a v hF => h P (wld S hd hS false) rfl o ρ₀ a v (hF.mono hΛ0 le_rfl q4 le_rfl)⟩
  obtain ⟨C₃, v₁, hC₃, hv₁, H⟩ := kap_le_all (wld S hd hS θ) hD hΛ q2 hC₀ hγ H
  refine core hd hψ (hch.trans_le hq) (hch ▸ strong_of hd hD) S hC hC₃ A (fun ω b => ?_) fun B hB ω => ?_
  · rw [hkD, hkE]
    exact ratio hch hΛ hv₁ hSeq.fam H (hι ω) b
  · rw [hlaw]
    obtain ⟨m, t, -, -, -, -, h⟩ := hι ω
    have h7 : Tendsto (fun n => (row S θ ψ D (o (m n)) ((wld S hd hS θ).med (o (m n)) ψ s) (t n)).2.2 0) atTop (𝓝 ((ι ω).2.2 0)) := (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).tendsto (ι ω)).comp h
    have h8 := (ae_first hB (fun n => measurable_row S θ (o (m n)) (t n - ((0 : ℕ) : ℝ≥0)) hψ.le _) h7).2
    exact ae_good hB hC h8 ((h6 (ι ω) (hι ω) 0).mono fun _ h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)

/-- **Step C8 (certificates)**: (S5) and (S6) for the canonical data on the limits of rows, from C6 and B6 (in the form with `IsCh`). -/
theorem main_c (d : ℕ) [NeZero d] (h6 : Rws.StC6 d) (hB6 : StB6c d) : Rws.StC8 d := by
  intro hd K
  obtain ⟨p₀, hp₀, h⟩ := of_rows h6 hB6 hd K
  refine ⟨p₀, hp₀, fun ψ q D s hψ hc hq hD hs hs' hDN Λ hΛ => ⟨1, le_rfl, fun P _ S hS θ o ρ v hSeq => ?_⟩⟩
  exact h ψ q D s hψ hc hq hD hs hs' hDN Λ hΛ P S hS θ o ρ v hSeq _ Subtype.val (fun e => e.2) (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl

/-- **Step C8 (certificates)**, from C6 and B6 -/
theorem main (d : ℕ) [NeZero d] (h6 : Rws.StC6 d) (hB6 : StB6 d) : Rws.StC8 d := main_c d h6 hB6.c

end AlmostSureLFPP.Cpt
