import PositiveQMetric.S07.PointMoments
import PositiveQMetric.S07.PolygonFallback

/-!
# Normalizing the actual raw starting core

SV-07.7, Lemma 7.2/(7.4), paper text lines 1544–1553, using the raw
construction in the proof of Lemma 4.5, lines 1164–1171. The auxiliary
inequalities below normalize the literal geometric bound. The cutoff
terminal field remains `Xₙ`.
-/

noncomputable section
open MeasureTheory Set

namespace PositiveQMetric

theorem normalized_raw_endpoint_le_budget
    {d : ℕ} {Ω : Type*} (H X : ℕ → Ω → C(Space d, ℝ))
    {b B : ℕ → ℝ} {ξ Q δ C Cq K L A a : ℝ}
    (hB : ∀ n, 0 < B n) (hC : 0 ≤ C) (hCq : 0 ≤ Cq)
    (hb : ∀ n, b n ≤ Cq * B n)
    (hratio : ∀ t k : ℕ, B t/B (t+k) ≤ K*pow2 ((1-ξ*Q+δ)*k))
    (hLedge : C*Cq*K ≤ L) (hLterm : C*K/B 0 ≤ L)
    (n : ℕ) (x : Space d) (ω : Ω) :
    (C * (∑ k ∈ Finset.range n, (1+(k:ℝ))^a * rscale k * b (n-k) *
      Real.exp (ξ*s07_localSup (H k ω) x A a k)) +
      C*(1+(n:ℝ))^a*rscale n*Real.exp (ξ*s07_localSup (X n ω) x A a n))/B n ≤
        s07_endpointBudget H X ξ (ξ*Q-δ) L A a n x ω := by
  have hedge (k : ℕ) (hk : k ∈ Finset.range n) :
      C*((1+(k:ℝ))^a*rscale k*b (n-k)*
        Real.exp (ξ*s07_localSup (H k ω) x A a k))/B n ≤
      L*(1+(k:ℝ))^a*pow2 (-(ξ*Q-δ)*k)*
        Real.exp (ξ*s07_localSup (H k ω) x A a k) := by
    have he := normalized_raw_chain_coefficient hB hCq hb hratio
      (show k ≤ n by exact (Finset.mem_range.mp hk).le)
    have hm := mul_le_mul_of_nonneg_left he
      (show 0 ≤ C*(1+(k:ℝ))^a*Real.exp (ξ*s07_localSup (H k ω) x A a k) by positivity)
    calc
      _ = (C*(1+(k:ℝ))^a*Real.exp (ξ*s07_localSup (H k ω) x A a k))*
          (rscale k*b (n-k)/B n) := by ring
      _ ≤ _ := hm
      _ = (C*Cq*K)*((1+(k:ℝ))^a*pow2 (-(ξ*Q-δ)*k)*
            Real.exp (ξ*s07_localSup (H k ω) x A a k)) := by ring
      _ ≤ L*((1+(k:ℝ))^a*pow2 (-(ξ*Q-δ)*k)*
            Real.exp (ξ*s07_localSup (H k ω) x A a k)) :=
        mul_le_mul_of_nonneg_right hLedge (by positivity)
      _ = _ := by ring
  have hterm :
      C*(1+(n:ℝ))^a*rscale n*Real.exp (ξ*s07_localSup (X n ω) x A a n)/B n ≤
      L*(1+(n:ℝ))^a*pow2 (-(ξ*Q-δ)*n)*
        Real.exp (ξ*s07_localSup (X n ω) x A a n) := by
    have he := normalized_terminal_chain_coefficient hB hratio n
    have hm := mul_le_mul_of_nonneg_left he
      (show 0 ≤ C*(1+(n:ℝ))^a*Real.exp (ξ*s07_localSup (X n ω) x A a n) by positivity)
    calc
      _ = (C*(1+(n:ℝ))^a*Real.exp (ξ*s07_localSup (X n ω) x A a n))*
          (rscale n/B n) := by ring
      _ ≤ _ := hm
      _ = (C*K/B 0)*((1+(n:ℝ))^a*pow2 (-(ξ*Q-δ)*n)*
            Real.exp (ξ*s07_localSup (X n ω) x A a n)) := by ring
      _ ≤ L*((1+(n:ℝ))^a*pow2 (-(ξ*Q-δ)*n)*
            Real.exp (ξ*s07_localSup (X n ω) x A a n)) :=
        mul_le_mul_of_nonneg_right hLterm (by positivity)
      _ = _ := by ring
  dsimp [s07_endpointBudget]
  have hs := Finset.sum_le_sum hedge
  rw [← Finset.sum_div, ← Finset.mul_sum] at hs
  exact (by simpa only [add_div] using add_le_add hs hterm)

/-- The actual macroscopic core up to the cutoff is dominated by the
selected scalar budget. The strictly positive relative rate removes its
remaining dyadic factor. -/
theorem normalized_raw_core_le_selected
    {d : ℕ} {Ω : Type*} (H X : ℕ → Ω → C(Space d, ℝ))
    {b B : ℕ → ℝ} {ξ Q δ C Cq K L Lf R Rf : ℝ}
    (hB : ∀ n, 0 < B n) (hC : 0 ≤ C) (hCq : 0 ≤ Cq) (hK : 0 ≤ K)
    (hb : ∀ n, b n ≤ Cq*B n)
    (hratio : ∀ t k : ℕ, B t/B (t+k) ≤ K*pow2 ((1-ξ*Q+δ)*k))
    (hrate : 0 ≤ ξ*Q-δ) (hLedge : C*Cq*K ≤ L) (hLterm : C*K/B 0 ≤ L)
    {n r : ℕ} (hrn : r ≤ n) (ω : Ω) :
    (if r<n then C*Real.exp (C*(r:ℝ))*rscale r*b (n-r)*
        Real.exp (ξ*s07_globalSup (H r ω) R)
     else C*Real.exp (C*(n:ℝ))*rscale n*
        Real.exp (ξ*s07_globalSup (X n ω) R))/B n ≤
      s07_selectedCoreBudget H X ξ C L Lf R Rf n r ω := by
  rw [s07_selectedCoreBudget, if_pos hrn]
  by_cases hr : r<n
  · simp only [if_pos hr]
    have he := normalized_raw_chain_coefficient hB hCq hb hratio hrn
    have hp := pow2_negative_rate_le_one hrate r
    have he' : rscale r*b (n-r)/B n ≤ Cq*K :=
      he.trans (mul_le_of_le_one_right (mul_nonneg hCq hK) hp)
    calc
      _ = (C*Real.exp (C*(r:ℝ))*Real.exp (ξ*s07_globalSup (H r ω) R))*
        (rscale r*b (n-r)/B n) := by ring
      _ ≤ (C*Real.exp (C*(r:ℝ))*Real.exp (ξ*s07_globalSup (H r ω) R))*(Cq*K) :=
        mul_le_mul_of_nonneg_left he' (by positivity)
      _ ≤ (C*Cq*K)*(Real.exp (C*(r:ℝ))*Real.exp (ξ*s07_globalSup (H r ω) R)) :=
        le_of_eq (by ring)
      _ ≤ L*(Real.exp (C*(r:ℝ))*Real.exp (ξ*s07_globalSup (H r ω) R)) :=
        mul_le_mul_of_nonneg_right hLedge (by positivity)
      _ = _ := by ring
  · have hrEq : r=n := by omega
    subst r
    simp only [lt_self_iff_false, if_false]
    have he := normalized_terminal_chain_coefficient hB hratio n
    have he' : rscale n/B n ≤ K/B 0 :=
      he.trans (mul_le_of_le_one_right (div_nonneg hK (hB 0).le)
        (pow2_negative_rate_le_one hrate n))
    calc
      _ = (C*Real.exp (C*(n:ℝ))*Real.exp (ξ*s07_globalSup (X n ω) R))*(rscale n/B n) := by ring
      _ ≤ (C*Real.exp (C*(n:ℝ))*Real.exp (ξ*s07_globalSup (X n ω) R))*(K/B 0) :=
        mul_le_mul_of_nonneg_left he' (by positivity)
      _ = (C*K/B 0)*(Real.exp (C*(n:ℝ))*Real.exp (ξ*s07_globalSup (X n ω) R)) := by ring
      _ ≤ L*(Real.exp (C*(n:ℝ))*Real.exp (ξ*s07_globalSup (X n ω) R)) :=
        mul_le_mul_of_nonneg_right hLterm (by positivity)
      _ = _ := by ring

/-- The fixed polygon is paid only on the above-cutoff branch. A
nonnegative relative rate bounds the inverse envelope by `2ⁿ`. -/
theorem polygon_fallback_normalized_le_selected
    {d : ℕ} {ι : Type*} (Γ : E22BufferedFamily d ι)
    {Ω : Type*} (H X : ℕ → Ω → C(Space d, ℝ))
    {B : ℕ → ℝ} {ξ Q δ C K L Lf R : ℝ}
    (hB : ∀ n, 0 < B n) (hξ : 0 ≤ ξ) (hK : 0 ≤ K)
    (hratio : ∀ t k : ℕ, B t/B (t+k) ≤ K*pow2 ((1-ξ*Q+δ)*k))
    (hrate : 0 ≤ ξ*Q-δ)
    (hLf : (2*Γ.R*Γ.segments)*K/B 0 ≤ Lf)
    {n r : ℕ} (hr : n<r) (g : ι) (ω : Ω) :
    HigherDimLFPP.lfppDistOn ξ (X n ω) (Γ.domain g) (Γ.x g) (Γ.y g)/B n ≤
      s07_selectedCoreBudget H X ξ C L Lf R Γ.R n r ω := by
  have hpoly := (buffered_family_distance_le_sup Γ hξ (X n ω) g).2
  have hrat := hratio 0 n
  rw [Nat.zero_add] at hrat
  have hpow : pow2 ((1-ξ*Q+δ)*(n:ℝ)) ≤ pow2 (n:ℝ) := by
    apply pow2_mono
    nlinarith [mul_nonneg hrate (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hinv : (B n)⁻¹ ≤ (K/B 0)*pow2 (n:ℝ) := by
    have hr' := hrat.trans (mul_le_mul_of_nonneg_left hpow hK)
    calc
      _ = (B 0/B n)/B 0 := by field_simp [(hB 0).ne', (hB n).ne']
      _ ≤ (K*pow2 (n:ℝ))/B 0 := div_le_div_of_nonneg_right hr' (hB 0).le
      _ = _ := by ring
  rw [s07_selectedCoreBudget, if_neg (by omega)]
  have hpowexp : pow2 (n:ℝ) = Real.exp (Real.log 2*(n:ℝ)) := by
    rw [pow2, Real.rpow_def_of_pos (by norm_num)]
  calc
    _ ≤ (2*Γ.R*Γ.segments)*Real.exp (ξ*s07_globalSup (X n ω) Γ.R)/B n :=
      div_le_div_of_nonneg_right hpoly (hB n).le
    _ ≤ (2*Γ.R*Γ.segments)*Real.exp (ξ*s07_globalSup (X n ω) Γ.R)*
        ((K/B 0)*pow2 (n:ℝ)) := by
      rw [div_eq_mul_inv _ (B n)]
      exact mul_le_mul_of_nonneg_left hinv
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Γ.R_pos.le)
          (Nat.cast_nonneg _)) (Real.exp_pos _).le)
    _ = ((2*Γ.R*Γ.segments)*K/B 0)*(pow2 (n:ℝ)*
        Real.exp (ξ*s07_globalSup (X n ω) Γ.R)) := by ring
    _ ≤ Lf*(pow2 (n:ℝ)*Real.exp (ξ*s07_globalSup (X n ω) Γ.R)) :=
      mul_le_mul_of_nonneg_right hLf (by positivity)
    _ = Lf*pow2 (n:ℝ)*Real.exp (ξ*s07_globalSup (X n ω) Γ.R) := by ring
    _ = _ := by rw [hpowexp]

theorem s07_endpointBudget_nonneg
    {d : ℕ} {Ω : Type*} (H X : ℕ → Ω → C(Space d, ℝ))
    {ξ rate L A a : ℝ} (hL : 0 ≤ L) (n : ℕ) (x : Space d) (ω : Ω) :
    0 ≤ s07_endpointBudget H X ξ rate L A a n x ω := by
  unfold s07_endpointBudget
  apply add_nonneg
  · exact Finset.sum_nonneg fun k _ => by positivity
  · positivity

/-- Pointwise conversion of the exact earlier raw construction into
three scalar budgets. This lemma proves its own endpoint and core
normalizations; the only distance estimate supplied is the earlier raw
unnormalized geometric construction. -/
theorem raw_distance_normalized_le_budgets
    {d : ℕ} {ι : Type*} (Γ : E22BufferedFamily d ι)
    {Ω : Type*} (H X : ℕ → Ω → C(Space d, ℝ))
    {b B : ℕ → ℝ} {ξ Q δ C Cq K L Lf A a R : ℝ}
    (hB : ∀ n, 0 < B n) (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (hCq : 0 ≤ Cq)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hb : ∀ n, b n ≤ Cq*B n)
    (hratio : ∀ t k : ℕ, B t/B (t+k) ≤ K*pow2 ((1-ξ*Q+δ)*k))
    (hrate : 0 ≤ ξ*Q-δ) (hLedge : C*Cq*K ≤ L) (hLterm : C*K/B 0 ≤ L)
    (hLf : (2*Γ.R*Γ.segments)*K/B 0 ≤ Lf)
    (n r : ℕ) (g : ι) (ω : Ω)
    (hRaw : r ≤ n →
      HigherDimLFPP.lfppDistOn ξ (X n ω) (Γ.domain g) (Γ.x g) (Γ.y g) ≤
        (if r<n then C*Real.exp (C*(r:ℝ))*rscale r*b (n-r)*
            Real.exp (ξ*s07_globalSup (H r ω) R)
         else C*Real.exp (C*(n:ℝ))*rscale n*Real.exp (ξ*s07_globalSup (X n ω) R)) +
        C*(∑ k ∈ Finset.range n, (1+(k:ℝ))^a*rscale k*b (n-k)*
          (Real.exp (ξ*s07_localSup (H k ω) (Γ.x g) A a k)+
           Real.exp (ξ*s07_localSup (H k ω) (Γ.y g) A a k))) +
        C*(1+(n:ℝ))^a*rscale n*
          (Real.exp (ξ*s07_localSup (X n ω) (Γ.x g) A a n)+
           Real.exp (ξ*s07_localSup (X n ω) (Γ.y g) A a n))) :
    HigherDimLFPP.lfppDistOn ξ (X n ω) (Γ.domain g) (Γ.x g) (Γ.y g)/B n ≤
      s07_selectedCoreBudget H X ξ C L Lf R Γ.R n r ω +
      s07_endpointBudget H X ξ (ξ*Q-δ) L A a n (Γ.x g) ω +
      s07_endpointBudget H X ξ (ξ*Q-δ) L A a n (Γ.y g) ω := by
  by_cases hrn : r ≤ n
  · have hcore := normalized_raw_core_le_selected H X hB hC hCq hK hb hratio
      hrate hLedge hLterm (Lf := Lf) (R := R) (Rf := Γ.R) hrn ω
    have hx := normalized_raw_endpoint_le_budget H X hB hC hCq hb hratio
      hLedge hLterm n (Γ.x g) ω (A := A) (a := a)
    have hy := normalized_raw_endpoint_le_budget H X hB hC hCq hb hratio
      hLedge hLterm n (Γ.y g) ω (A := A) (a := a)
    have hbound := div_le_div_of_nonneg_right (hRaw hrn) (hB n).le
    have hs := add_le_add (add_le_add hcore hx) hy
    apply hbound.trans
    convert hs using 1
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  · have hf := polygon_fallback_normalized_le_selected Γ H X hB hξ hK hratio
      hrate hLf (C := C) (L := L) (R := R) (show n<r by omega) g ω
    have hx := s07_endpointBudget_nonneg H X hL n (Γ.x g) ω
      (ξ := ξ) (rate := ξ*Q-δ) (A := A) (a := a)
    have hy := s07_endpointBudget_nonneg H X hL n (Γ.y g) ω
      (ξ := ξ) (rate := ξ*Q-δ) (A := A) (a := a)
    linarith

end PositiveQMetric
