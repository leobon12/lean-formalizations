import LFPPSmallDisorder.Hess.Edge

/-!
# P5b — The resolvent comparison: SD (5.11)–(5.13)

Packet P-LS-P5b of `planning/PACKETS-LS.md` (nodes `SD:eq5.11`, `SD:eq5.12#periodic-images`, `SD:eq5.12`, `SD:eq5.13`;
source SD l. 1007–1032, `blueprint/LS-PROOFS-45.md` P45-5.3a–b). The headline `P_P5b_edge_lower` is copied verbatim from
the probe `planning/drafts/PLAN-LS/Probe.lean`.

Normalization: `t = a/h`, `v = hν`, `D = v I + t L_M` (`L_M = cycleLap M`), `R(v) = M⁻¹ tr D⁻¹ = Rres M t v`.

**Method (no Fourier analysis, no random walks; the plan's Lean route P45-5.3a).**
* For `v, t > 0` let `s = √(v(v + 4t))` and `ρ = (v + 2t − s)/(2t) ∈ (0, 1)` (`exists_resolvent_rho`); it is the root of
  `t ρ² − (v + 2t) ρ + t = 0` in `(0, 1)`, and `s ρ = t(1 − ρ²)`.
* **(5.11)** The lattice Green function `G_∞(x) = ρ^|x| / s` on `ℤ` solves `v G + t(2G − G(·+1) − G(·−1)) = δ₀`
  (`latGreen_eq`); its diagonal value is `G_∞(0) = 1/√(ν(4a + h²ν))` (`P5b_eq511_lattice`).
* **Periodic images.** `Σ_{z∈ℤ} G_∞(e + zM) = (ρ^e + ρ^{M−e}) / ((1 − ρ^M) s)` for `0 ≤ e < M`
  (`hasSum_latGreen_images`, two geometric series). The circulant matrix `cycGreen M ρ` with entries
  `ρ^e + ρ^{M−e}`, `e = (k − i) mod M`, satisfies `D · cycGreen = s (1 − ρ^M) I` (`cycRes_mul_cycGreen`, from the
  three-term recurrence `cycProf_recur`), so `D⁻¹ = (s(1 − ρ^M))⁻¹ cycGreen` (`cycRes_inv_eq`, `Matrix.inv_eq_right_inv`);
  every entry of `D⁻¹` is the image sum of `G_∞` (`cycRes_inv_apply`), and
  `R(v) = (1 + ρ^M)/(s (1 − ρ^M)) ≥ 1/s` (`Rres_eq_cycGreen`, `inv_sqrt_le_Rres`, `P5b_eq512_images`).
* **(5.12)** With `ν(s) = (√(4a² + h²/s²) − 2a)/h²` one has `√(ν(4a + h²ν)) = 1/s` (`nuOfS_spec`), so `R(hν) ≥ s`, and
  the strict decrease of `R` with `R(K(s)) = s` (U1) gives `K(s)/h ≥ ν(s)` (`P5b_eq512_Kres`).
* **(5.13)** The pointwise bound `ν/2 + 2g/√(ν(4a + h²ν)) ≥ (3/2) a^{−1/3} g^{2/3} (1 + 3h²g^{2/3}/(4a^{4/3}))^{−1/3}`
  (`edgeLower_pointwise`): with `A = a^{1/3}`, `G = g^{1/3}`, `w³ = 1 + 3h²G²/(4A⁴)`, either `ν ≥ 3G²/A` (then `ν/2`
  alone suffices), or `4a + h²ν ≤ 4A³w³` and the AM–GM step `u²/2 + c³/u ≥ (3/2)c²` (`amgm_three_halves_sq`) with
  `u = √ν`, `c = G/√(Aw)`. Hence `inf_{s>0} [K(s)/(2h) + 2sg] ≥ …` (`P5b_eq513`), and the headline follows from H1's
  `iInf_Kres_div_add_eq_edgeFn` (`inf_{s>0} [K(s)/(2h) + 2sb] = 𝖾(4hb)/(2h)`).

All infima are over the subtype `Set.Ioi 0` (ruling LS7). The helpers need only `M ≥ 2`; the SD-form statements keep
the probe's `M ≥ 3`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Matrix

namespace LFPPSmallDisorder

/-! ### The periodized Green function and the cycle resolvent -/

/-- The periodized lattice profile `f(e) = ρ^e + ρ^{M−e}` at `e = y mod M` (up to the factor `((1 − ρ^M) s)⁻¹`,
the sum `Σ_{z∈ℤ} ρ^{|e + zM|}` of the periodic images, `hasSum_latGreen_images`). -/
def cycProf (M : ℕ) (ρ : ℝ) (y : Fin M) : ℝ := ρ ^ (y : ℕ) + ρ ^ (M - (y : ℕ))

/-- The circulant matrix with entries `cycProf M ρ (k − i)`: up to a scalar, the inverse of `v I + t L_M`. -/
def cycGreen (M : ℕ) (ρ : ℝ) : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i k => cycProf M ρ (k - i)

/-- The three-term recurrence of the periodized profile: `(v + 2t) f(x) − t f(x−1) − t f(x+1) = s(1 − ρ^M) δ_{x,0}`
on `ℤ/M` (`M = m + 2`), where `ρ` solves `t ρ² − (v + 2t) ρ + t = 0` and `s ρ = t(1 − ρ²)`. -/
theorem cycProf_recur (m : ℕ) {t v ρ s : ℝ} (hρ : ρ ≠ 0) (hq : (v + 2 * t) * ρ = t * (1 + ρ ^ 2))
    (hs : s * ρ = t * (1 - ρ ^ 2)) (x : Fin (m + 2)) :
    v * cycProf (m + 2) ρ x + t * (2 * cycProf (m + 2) ρ x - cycProf (m + 2) ρ (x - 1)
      - cycProf (m + 2) ρ (x + 1)) = if x = 0 then s * (1 - ρ ^ (m + 2)) else 0 := by
  by_cases hx : x = 0
  · subst hx
    have h1 : ((0 - 1 : Fin (m + 2)) : ℕ) = m + 1 := by simp [Fin.coe_neg_one]
    have h2 : ((0 + 1 : Fin (m + 2)) : ℕ) = 1 := by simp
    simp only [cycProf, h1, h2, Fin.val_zero, ↓reduceIte, Nat.sub_zero, pow_zero]
    have h3 : m + 2 - (m + 1) = 1 := by omega
    have h4 : m + 2 - 1 = m + 1 := by omega
    rw [h3, h4]
    apply mul_right_cancel₀ hρ
    linear_combination (1 + ρ ^ (m + 2)) * hq - (1 - ρ ^ (m + 2)) * hs
  · simp only [hx, ↓reduceIte]
    obtain ⟨e, he⟩ : ∃ e, (x : ℕ) = e + 1 := ⟨(x : ℕ) - 1, by
      have : (x : ℕ) ≠ 0 := fun h => hx (Fin.ext h); omega⟩
    have hsub : ((x - 1 : Fin (m + 2)) : ℕ) = e := by
      rw [Fin.coe_sub_one]; simp [hx, he]
    have hxlt : e + 1 < m + 2 := he ▸ x.isLt
    by_cases hl : x = Fin.last (m + 1)
    · have hadd : ((x + 1 : Fin (m + 2)) : ℕ) = 0 := by rw [Fin.val_add_one]; simp [hl]
      have hem : e = m := by
        have := congrArg Fin.val hl; simp only [Fin.val_last] at this; omega
      subst hem
      simp only [cycProf, hsub, hadd, he, Nat.sub_zero, pow_zero]
      have h3 : e + 2 - (e + 1) = 1 := by omega
      have h4 : e + 2 - e = 2 := by omega
      rw [h3, h4]
      linear_combination (ρ ^ e + 1) * hq
    · have hadd : ((x + 1 : Fin (m + 2)) : ℕ) = e + 2 := by rw [Fin.val_add_one]; simp [hl, he]
      have hel : e + 2 < m + 2 := by
        have : (x : ℕ) ≠ m + 1 := fun h => hl (Fin.ext (by simp [h]))
        omega
      obtain ⟨r, hr⟩ : ∃ r, m = e + 1 + r := ⟨m - e - 1, by omega⟩
      subst hr
      simp only [cycProf, hsub, hadd, he]
      have h3 : e + 1 + r + 2 - (e + 1) = r + 2 := by omega
      have h4 : e + 1 + r + 2 - e = r + 3 := by omega
      have h5 : e + 1 + r + 2 - (e + 2) = r + 1 := by omega
      rw [h3, h4, h5]
      linear_combination (ρ ^ e + ρ ^ (r + 1)) * hq

/-- `(v I + t L_M) · cycGreen M ρ = s(1 − ρ^M) I` (`M = m + 2`). -/
theorem cycRes_mul_cycGreen (m : ℕ) {t v ρ s : ℝ} (hρ : ρ ≠ 0) (hq : (v + 2 * t) * ρ = t * (1 + ρ ^ 2))
    (hs : s * ρ = t * (1 - ρ ^ 2)) :
    (v • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) + t • cycleLap (m + 2)) * cycGreen (m + 2) ρ
      = (s * (1 - ρ ^ (m + 2))) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) := by
  ext i k
  rw [Matrix.mul_apply']
  change ((v • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) + t • cycleLap (m + 2)) *ᵥ
    fun j => cycGreen (m + 2) ρ j k) i = _
  have hsymm : (finRotate (m + 2)).symm i = i - 1 := by
    rw [Equiv.symm_apply_eq, finRotate_apply, sub_add_cancel]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cycleLap_mulVec, hsymm, finRotate_apply,
    cycGreen, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply]
  have e1 : k - (i + 1) = (k - i) - 1 := by abel
  have e2 : k - (i - 1) = (k - i) + 1 := by abel
  rw [e1, e2, cycProf_recur m hρ hq hs (k - i)]
  by_cases hik : i = k
  · subst hik; simp
  · have : k - i ≠ 0 := fun h => hik (sub_eq_zero.mp h).symm
    simp [hik, this]

/-- The decay rate `ρ = (v + 2t − √(v(v+4t)))/(2t) ∈ (0, 1)` of the lattice Green function: the small root of
`t ρ² − (v + 2t) ρ + t = 0`, with `√(v(v+4t)) ρ = t(1 − ρ²)`. -/
theorem exists_resolvent_rho {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (v + 2 * t) * ρ = t * (1 + ρ ^ 2) ∧
      Real.sqrt (v * (v + 4 * t)) * ρ = t * (1 - ρ ^ 2) := by
  set s := Real.sqrt (v * (v + 4 * t)) with hs_def
  have hs2 : s ^ 2 = v * (v + 4 * t) := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hlt : s < v + 2 * t := by nlinarith
  have hgt : v < s := by nlinarith
  refine ⟨(v + 2 * t - s) / (2 * t), div_pos (by linarith) (by positivity), ?_, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · field_simp
    linear_combination (-1 : ℝ) * hs2
  · field_simp
    linear_combination (-1 : ℝ) * hs2

/-- `tr cycGreen M ρ = M (1 + ρ^M)`: every diagonal entry equals `1 + ρ^M`. -/
theorem trace_cycGreen (M : ℕ) (ρ : ℝ) : (cycGreen M ρ).trace = M * (1 + ρ ^ M) := by
  have h0 : ∀ i : Fin M, ((i - i : Fin M) : ℕ) = 0 := fun i =>
    (Fin.coe_sub_iff_le.mpr le_rfl).trans (Nat.sub_self _)
  simp [Matrix.trace, cycGreen, cycProf, h0]
  ring

/-- Closed form of the cycle resolvent trace: `R(v) = (1 + ρ^M)/(√(v(v+4t)) (1 − ρ^M))` (`M = m + 2`). -/
theorem Rres_eq_cycGreen (m : ℕ) {t v ρ : ℝ} (ht : 0 < t) (hv : 0 < v) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hq : (v + 2 * t) * ρ = t * (1 + ρ ^ 2)) (hs : Real.sqrt (v * (v + 4 * t)) * ρ = t * (1 - ρ ^ 2)) :
    Rres (m + 2) t v = (1 + ρ ^ (m + 2)) / (Real.sqrt (v * (v + 4 * t)) * (1 - ρ ^ (m + 2))) := by
  set s := Real.sqrt (v * (v + 4 * t))
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hpow : ρ ^ (m + 2) < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hc : s * (1 - ρ ^ (m + 2)) ≠ 0 := (mul_pos hs0 (by linarith)).ne'
  have hinv : (v • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) + t • cycleLap (m + 2))⁻¹
      = (s * (1 - ρ ^ (m + 2)))⁻¹ • cycGreen (m + 2) ρ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, cycRes_mul_cycGreen m hρ0.ne' hq hs, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [Rres, hinv, Matrix.trace_smul, trace_cycGreen, smul_eq_mul]
  have hM : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Periodic images (raw form).** `R(v) ≥ 1/√(v(v + 4t))` for every cycle with `M ≥ 2`, `t, v > 0`. -/
theorem inv_sqrt_le_Rres (M : ℕ) (hM : 2 ≤ M) {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    (Real.sqrt (v * (v + 4 * t)))⁻¹ ≤ Rres M t v := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  obtain ⟨ρ, hρ0, hρ1, hq, hs⟩ := exists_resolvent_rho ht hv
  rw [Rres_eq_cycGreen m ht hv hρ0 hρ1 hq hs]
  have hs0 : 0 < Real.sqrt (v * (v + 4 * t)) := Real.sqrt_pos.mpr (by positivity)
  have hpow : ρ ^ (m + 2) < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hpow0 : 0 ≤ ρ ^ (m + 2) := by positivity
  rw [inv_eq_one_div, div_le_div_iff₀ hs0 (mul_pos hs0 (by linarith))]
  nlinarith

/-! ### SD (5.11): the lattice Green function and its periodic images -/

/-- SD (5.11): the Green function of `v I + t L_ℤ` on the lattice `ℤ`, `G_∞(x) = ρ^{|x|}/√(v(v+4t))`. -/
def latGreen (t v ρ : ℝ) (x : ℤ) : ℝ := ρ ^ x.natAbs / Real.sqrt (v * (v + 4 * t))

/-- SD (5.11): `G_∞` solves the lattice equation `v G(x) + t(2G(x) − G(x+1) − G(x−1)) = δ_{x,0}` on `ℤ`. -/
theorem latGreen_eq {t v ρ : ℝ} (ht : 0 < t) (hv : 0 < v) (hρ : ρ ≠ 0)
    (hq : (v + 2 * t) * ρ = t * (1 + ρ ^ 2)) (hs : Real.sqrt (v * (v + 4 * t)) * ρ = t * (1 - ρ ^ 2)) (x : ℤ) :
    v * latGreen t v ρ x + t * (2 * latGreen t v ρ x - latGreen t v ρ (x + 1) - latGreen t v ρ (x - 1))
      = if x = 0 then 1 else 0 := by
  have hs0 : 0 < Real.sqrt (v * (v + 4 * t)) := Real.sqrt_pos.mpr (by positivity)
  unfold latGreen
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, x.natAbs = n + 1 := ⟨x.natAbs - 1, by omega⟩
    have h1 : (x + 1).natAbs = n := by omega
    have h2 : (x - 1).natAbs = n + 2 := by omega
    rw [hn, h1, h2]; simp only [hx.ne, ↓reduceIte]
    field_simp
    linear_combination ρ ^ n * hq
  · simp only [Int.natAbs_zero, zero_add, zero_sub, Int.natAbs_neg, Int.natAbs_one, ↓reduceIte, pow_zero, pow_one]
    field_simp
    apply mul_right_cancel₀ hρ
    linear_combination hq - hs
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, x.natAbs = n + 1 := ⟨x.natAbs - 1, by omega⟩
    have h1 : (x + 1).natAbs = n + 2 := by omega
    have h2 : (x - 1).natAbs = n := by omega
    rw [hn, h1, h2]; simp only [hx.ne', ↓reduceIte]
    field_simp
    linear_combination ρ ^ n * hq

/-- The periodic images of the lattice kernel: `Σ_{z∈ℤ} G_∞(e + zM) = (ρ^e + ρ^{M−e})/((1 − ρ^M) √(v(v+4t)))`
for `0 ≤ e < M` (two geometric series). -/
theorem hasSum_latGreen_images (M : ℕ) (hM : 0 < M) {t v ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (e : ℕ)
    (he : e < M) :
    HasSum (fun z : ℤ => latGreen t v ρ (e + z * M))
      ((ρ ^ e + ρ ^ (M - e)) / (1 - ρ ^ M) / Real.sqrt (v * (v + 4 * t))) := by
  set s := Real.sqrt (v * (v + 4 * t))
  have hpow : ρ ^ M < 1 := pow_lt_one₀ hρ0.le hρ1 hM.ne'
  have hg := hasSum_geometric_of_lt_one (pow_nonneg hρ0.le M) hpow
  have h1 : HasSum (fun n : ℕ => latGreen t v ρ ((e : ℤ) + (n : ℤ) * M)) (ρ ^ e / (1 - ρ ^ M) / s) := by
    have hf : (fun n : ℕ => latGreen t v ρ ((e : ℤ) + (n : ℤ) * M)) = fun n => ρ ^ e * (ρ ^ M) ^ n / s := by
      funext n
      have hn : ((e : ℤ) + (n : ℤ) * M).natAbs = e + M * n := by
        rw [show (e : ℤ) + (n : ℤ) * M = ((e + M * n : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      rw [latGreen, hn, pow_add, pow_mul]
    rw [hf, div_eq_mul_inv (ρ ^ e)]
    exact (hg.mul_left (ρ ^ e)).div_const s
  have h2 : HasSum (fun n : ℕ => latGreen t v ρ ((e : ℤ) + (-((n : ℤ) + 1)) * M))
      (ρ ^ (M - e) / (1 - ρ ^ M) / s) := by
    have hf : (fun n : ℕ => latGreen t v ρ ((e : ℤ) + (-((n : ℤ) + 1)) * M))
        = fun n => ρ ^ (M - e) * (ρ ^ M) ^ n / s := by
      funext n
      have hn : ((e : ℤ) + (-((n : ℤ) + 1)) * M).natAbs = (M - e) + M * n := by
        have hc : ((M - e : ℕ) : ℤ) = (M : ℤ) - e := by push_cast [he.le]; ring
        rw [show (e : ℤ) + (-((n : ℤ) + 1)) * M = -(((M - e) + M * n : ℕ) : ℤ) by push_cast [hc]; ring,
          Int.natAbs_neg, Int.natAbs_natCast]
      rw [latGreen, hn, pow_add, pow_mul]
    rw [hf, div_eq_mul_inv (ρ ^ (M - e))]
    exact (hg.mul_left (ρ ^ (M - e))).div_const s
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun z : ℤ => latGreen t v ρ (e + z * M)) h1 h2
  rw [show (ρ ^ e + ρ ^ (M - e)) / (1 - ρ ^ M) / s = ρ ^ e / (1 - ρ ^ M) / s + ρ ^ (M - e) / (1 - ρ ^ M) / s
    by ring]
  exact h3

/-- `(v I + t L_M)⁻¹ = (√(v(v+4t)) (1 − ρ^M))⁻¹ • cycGreen M ρ` (`M = m + 2`). -/
theorem cycRes_inv_eq (m : ℕ) {t v ρ : ℝ} (ht : 0 < t) (hv : 0 < v) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hq : (v + 2 * t) * ρ = t * (1 + ρ ^ 2)) (hs : Real.sqrt (v * (v + 4 * t)) * ρ = t * (1 - ρ ^ 2)) :
    (v • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) + t • cycleLap (m + 2))⁻¹
      = (Real.sqrt (v * (v + 4 * t)) * (1 - ρ ^ (m + 2)))⁻¹ • cycGreen (m + 2) ρ := by
  have hs0 : 0 < Real.sqrt (v * (v + 4 * t)) := Real.sqrt_pos.mpr (by positivity)
  have hpow : ρ ^ (m + 2) < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hc : Real.sqrt (v * (v + 4 * t)) * (1 - ρ ^ (m + 2)) ≠ 0 := (mul_pos hs0 (by linarith)).ne'
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, cycRes_mul_cycGreen m hρ0.ne' hq hs, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- SD l. 1013: the `M`-cycle kernel is the sum of the lattice kernel over periodic images,
`(v I + t L_M)⁻¹_{ik} = Σ_{z∈ℤ} G_∞((k − i) mod M + zM)` (`M = m + 2`). -/
theorem cycRes_inv_apply (m : ℕ) {t v ρ : ℝ} (ht : 0 < t) (hv : 0 < v) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hq : (v + 2 * t) * ρ = t * (1 + ρ ^ 2)) (hs : Real.sqrt (v * (v + 4 * t)) * ρ = t * (1 - ρ ^ 2))
    (i k : Fin (m + 2)) :
    (v • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) + t • cycleLap (m + 2))⁻¹ i k
      = ∑' z : ℤ, latGreen t v ρ (((k - i : Fin (m + 2)) : ℕ) + z * ((m + 2 : ℕ) : ℤ)) := by
  rw [cycRes_inv_eq m ht hv hρ0 hρ1 hq hs, (hasSum_latGreen_images (m + 2) (by omega) hρ0 hρ1 _
    (k - i).isLt).tsum_eq, Matrix.smul_apply, cycGreen, Matrix.of_apply, cycProf, smul_eq_mul]
  have hs0 : 0 < Real.sqrt (v * (v + 4 * t)) := Real.sqrt_pos.mpr (by positivity)
  have hpow : ρ ^ (m + 2) < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have : 1 - ρ ^ (m + 2) ≠ 0 := by linarith
  field_simp

/-! ### The elementary infimum bound (SD l. 1019–1030) -/

/-- AM–GM: `u²/2 + c³/u ≥ (3/2) c²` for `u, c > 0` (`u³ − 3c²u + 2c³ = (u − c)²(u + 2c)`). -/
theorem amgm_three_halves_sq {u c : ℝ} (hu : 0 < u) (hc : 0 < c) : 3 / 2 * c ^ 2 ≤ u ^ 2 / 2 + c ^ 3 / u := by
  rw [div_add_div _ _ two_ne_zero hu.ne', le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (u - c)) (by positivity : (0 : ℝ) ≤ u + 2 * c)]

/-- The pointwise bound of SD l. 1019–1030 in the variables `A = a^{1/3}`, `G = g^{1/3}`,
`w = (1 + 3h²G²/(4A⁴))^{1/3}`. -/
theorem edgeLower_pointwise_aux {A G w h ν : ℝ} (hA : 0 < A) (hG : 0 < G) (hw1 : 1 ≤ w)
    (hw3 : w ^ 3 = 1 + 3 * h ^ 2 * G ^ 2 / (4 * A ^ 4)) (hν : 0 < ν) :
    3 / 2 * A⁻¹ * G ^ 2 * w⁻¹ ≤ ν / 2 + 2 * G ^ 3 / Real.sqrt (ν * (4 * A ^ 3 + h ^ 2 * ν)) := by
  have hw : 0 < w := by linarith
  have hS0 : 0 < Real.sqrt (ν * (4 * A ^ 3 + h ^ 2 * ν)) := Real.sqrt_pos.mpr (by positivity)
  by_cases hcase : 3 * G ^ 2 / A ≤ ν
  · have h1 : 3 / 2 * A⁻¹ * G ^ 2 * w⁻¹ ≤ 3 / 2 * A⁻¹ * G ^ 2 := by
      have : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
      have : 0 ≤ 3 / 2 * A⁻¹ * G ^ 2 := by positivity
      nlinarith
    have h2 : 3 / 2 * A⁻¹ * G ^ 2 = 3 * G ^ 2 / A / 2 := by field_simp
    have h3 : 0 ≤ 2 * G ^ 3 / Real.sqrt (ν * (4 * A ^ 3 + h ^ 2 * ν)) := by positivity
    linarith
  · rw [not_le] at hcase
    have hνA : ν * A < 3 * G ^ 2 := by rwa [lt_div_iff₀ hA] at hcase
    set B := Real.sqrt (A * w) with hB_def
    have hB2 : B ^ 2 = A * w := Real.sq_sqrt (by positivity)
    have hB : 0 < B := Real.sqrt_pos.mpr (by positivity)
    set u := Real.sqrt ν with hu_def
    have hu2 : u ^ 2 = ν := Real.sq_sqrt hν.le
    have hu : 0 < u := Real.sqrt_pos.mpr hν
    have hS : Real.sqrt (ν * (4 * A ^ 3 + h ^ 2 * ν)) ≤ 2 * u * B ^ 3 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * u * B ^ 3)]
      apply Real.sqrt_le_sqrt
      have key : (2 * u * B ^ 3) ^ 2 = 4 * ν * A ^ 3 + h ^ 2 * ν * (3 * G ^ 2 / A) := by
        rw [show (2 * u * B ^ 3) ^ 2 = 4 * u ^ 2 * (B ^ 2) ^ 3 by ring, hu2, hB2,
          show 4 * ν * (A * w) ^ 3 = 4 * ν * A ^ 3 * w ^ 3 by ring, hw3]
        field_simp
      rw [key]
      have : h ^ 2 * ν * ν ≤ h ^ 2 * ν * (3 * G ^ 2 / A) :=
        mul_le_mul_of_nonneg_left hcase.le (by positivity)
      nlinarith
    have h2 : 2 * G ^ 3 / (2 * u * B ^ 3) ≤ 2 * G ^ 3 / Real.sqrt (ν * (4 * A ^ 3 + h ^ 2 * ν)) :=
      div_le_div_of_nonneg_left (by positivity) hS0 hS
    have h3 := amgm_three_halves_sq hu (div_pos hG hB)
    have e1 : 3 / 2 * A⁻¹ * G ^ 2 * w⁻¹ = 3 / 2 * (G / B) ^ 2 := by
      rw [div_pow, hB2]; field_simp
    have e2 : u ^ 2 / 2 + (G / B) ^ 3 / u = ν / 2 + 2 * G ^ 3 / (2 * u * B ^ 3) := by
      rw [hu2]; field_simp
    linarith

/-- SD l. 1019–1030: for `ν > 0`,
`ν/2 + 2g/√(ν(4a + h²ν)) ≥ (3/2) a^{−1/3} g^{2/3} (1 + 3h²g^{2/3}/(4a^{4/3}))^{−1/3}`. -/
theorem edgeLower_pointwise {a h g ν : ℝ} (ha : 0 < a) (hg : 0 < g) (hν : 0 < ν) :
    3 / 2 * a ^ (-(1 / 3) : ℝ) * g ^ (2 / 3 : ℝ) * (1 + 3 * h ^ 2 * g ^ (2 / 3 : ℝ) / (4 * a ^ (4 / 3 : ℝ))) ^ (-(1 / 3) : ℝ)
      ≤ ν / 2 + 2 * g / Real.sqrt (ν * (4 * a + h ^ 2 * ν)) := by
  have hA : 0 < a ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ha _
  have hG : 0 < g ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hg _
  have hg23 : g ^ (2 / 3 : ℝ) = (g ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  have ha43 : a ^ (4 / 3 : ℝ) = (a ^ (1 / 3 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  have ha3 : (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  have hg3 : (g ^ (1 / 3 : ℝ)) ^ 3 = g := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  set W := 1 + 3 * h ^ 2 * (g ^ (1 / 3 : ℝ)) ^ 2 / (4 * (a ^ (1 / 3 : ℝ)) ^ 4) with hW_def
  have hW1 : 1 ≤ W := by
    have : 0 ≤ 3 * h ^ 2 * (g ^ (1 / 3 : ℝ)) ^ 2 / (4 * (a ^ (1 / 3 : ℝ)) ^ 4) := by positivity
    linarith
  have hw1 : 1 ≤ W ^ (1 / 3 : ℝ) := Real.one_le_rpow hW1 (by norm_num)
  have hw3 : (W ^ (1 / 3 : ℝ)) ^ 3 = W := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  calc 3 / 2 * a ^ (-(1 / 3) : ℝ) * g ^ (2 / 3 : ℝ)
          * (1 + 3 * h ^ 2 * g ^ (2 / 3 : ℝ) / (4 * a ^ (4 / 3 : ℝ))) ^ (-(1 / 3) : ℝ)
        = 3 / 2 * (a ^ (1 / 3 : ℝ))⁻¹ * (g ^ (1 / 3 : ℝ)) ^ 2 * (W ^ (1 / 3 : ℝ))⁻¹ := by
          rw [hg23, ha43, Real.rpow_neg ha.le, Real.rpow_neg (by linarith)]
    _ ≤ ν / 2 + 2 * (g ^ (1 / 3 : ℝ)) ^ 3 / Real.sqrt (ν * (4 * (a ^ (1 / 3 : ℝ)) ^ 3 + h ^ 2 * ν)) :=
          edgeLower_pointwise_aux hA hG hw1 hw3 hν
    _ = ν / 2 + 2 * g / Real.sqrt (ν * (4 * a + h ^ 2 * ν)) := by rw [ha3, hg3]

/-! ### SD (5.11)–(5.13) in SD's variables and the headline -/

/-- `v(v + 4t) = ν(4a + h²ν)` at `v = hν`, `t = a/h`. -/
theorem sqrt_latticeSD_eq {a h ν : ℝ} (hh : 0 < h) :
    Real.sqrt (h * ν * (h * ν + 4 * (a / h))) = Real.sqrt (ν * (4 * a + h ^ 2 * ν)) := by
  congr 1
  field_simp
  ring

/-- **SD (5.11)** (node `SD:eq5.11`): the lattice Green function at `v = hν`, `t = a/h` solves the lattice equation
(it is the kernel of `(hν I + (a/h) L_ℤ)⁻¹`, decaying geometrically), and its diagonal value is
`R_{h,∞}(ν) = 1/√(ν(4a + h²ν))`. -/
theorem P5b_eq511_lattice {a h ν : ℝ} (ha : 0 < a) (hh : 0 < h) (hν : 0 < ν) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      (∀ x : ℤ, h * ν * latGreen (a / h) (h * ν) ρ x + a / h * (2 * latGreen (a / h) (h * ν) ρ x
        - latGreen (a / h) (h * ν) ρ (x + 1) - latGreen (a / h) (h * ν) ρ (x - 1)) = if x = 0 then 1 else 0) ∧
      latGreen (a / h) (h * ν) ρ 0 = (Real.sqrt (ν * (4 * a + h ^ 2 * ν)))⁻¹ := by
  have ht : 0 < a / h := div_pos ha hh
  have hv : 0 < h * ν := mul_pos hh hν
  obtain ⟨ρ, hρ0, hρ1, hq, hs⟩ := exists_resolvent_rho ht hv
  refine ⟨ρ, hρ0, hρ1, latGreen_eq ht hv hρ0.ne' hq hs, ?_⟩
  rw [latGreen, Int.natAbs_zero, pow_zero, sqrt_latticeSD_eq hh, one_div]

/-- **SD (5.12), periodic images** (node `SD:eq5.12#periodic-images`): every entry of the `M`-cycle kernel
`(hν I + (a/h) L_M)⁻¹` is the sum of the lattice kernel over periodic images, and
`R_h(hν) ≥ R_{h,∞}(ν) = 1/√(ν(4a + h²ν))`. -/
theorem P5b_eq512_images (M : ℕ) (hM : 3 ≤ M) {a h ν : ℝ} (ha : 0 < a) (hh : 0 < h) (hν : 0 < ν) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      (∀ i k : Fin M, ((h * ν) • (1 : Matrix (Fin M) (Fin M) ℝ) + (a / h) • cycleLap M)⁻¹ i k
        = ∑' z : ℤ, latGreen (a / h) (h * ν) ρ (((k - i : Fin M) : ℕ) + z * M)) ∧
      (Real.sqrt (ν * (4 * a + h ^ 2 * ν)))⁻¹ ≤ Rres M (a / h) (h * ν) := by
  have ht : 0 < a / h := div_pos ha hh
  have hv : 0 < h * ν := mul_pos hh hν
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  obtain ⟨ρ, hρ0, hρ1, hq, hs⟩ := exists_resolvent_rho ht hv
  refine ⟨ρ, hρ0, hρ1, cycRes_inv_apply m ht hv hρ0 hρ1 hq hs, ?_⟩
  rw [← sqrt_latticeSD_eq hh]
  exact inv_sqrt_le_Rres (m + 2) (by omega) ht hv

/-- `R_h(hν) ≥ 1/√(ν(4a + h²ν))` for every cycle with `M ≥ 3`. -/
theorem Rres_ge_lattice (M : ℕ) (hM : 3 ≤ M) {a h ν : ℝ} (ha : 0 < a) (hh : 0 < h) (hν : 0 < ν) :
    (Real.sqrt (ν * (4 * a + h ^ 2 * ν)))⁻¹ ≤ Rres M (a / h) (h * ν) := by
  obtain ⟨_, _, _, _, h⟩ := P5b_eq512_images M hM ha hh hν
  exact h

/-- The inverse of `ν ↦ 1/√(ν(4a + h²ν))`: `ν(s) = (√(4a² + h²/s²) − 2a)/h²`. -/
def nuOfS (a h s : ℝ) : ℝ := (Real.sqrt (4 * a ^ 2 + h ^ 2 / s ^ 2) - 2 * a) / h ^ 2

/-- `ν(s) > 0` and `√(ν(s)(4a + h²ν(s))) = 1/s`. -/
theorem nuOfS_spec {a h s : ℝ} (ha : 0 < a) (hh : 0 < h) (hs : 0 < s) :
    0 < nuOfS a h s ∧ Real.sqrt (nuOfS a h s * (4 * a + h ^ 2 * nuOfS a h s)) = s⁻¹ := by
  set q := Real.sqrt (4 * a ^ 2 + h ^ 2 / s ^ 2) with hq_def
  have hq2 : q ^ 2 = 4 * a ^ 2 + h ^ 2 / s ^ 2 := Real.sq_sqrt (by positivity)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hpos : 0 < h ^ 2 / s ^ 2 := by positivity
  have hq : 2 * a < q := by nlinarith
  refine ⟨div_pos (by linarith) (by positivity), ?_⟩
  have hprod : nuOfS a h s * (4 * a + h ^ 2 * nuOfS a h s) = (s ^ 2)⁻¹ := by
    simp only [nuOfS, ← hq_def]
    have hq2' : q ^ 2 * s ^ 2 = 4 * a ^ 2 * s ^ 2 + h ^ 2 := by rw [hq2]; field_simp
    field_simp
    linear_combination hq2'
  rw [hprod, Real.sqrt_inv, Real.sqrt_sq hs.le]

/-- **SD (5.12)** (node `SD:eq5.12`): `K_h(s)/h ≥ (√(4a² + h²s⁻²) − 2a)/h²` for every cycle with `M ≥ 3`. -/
theorem P5b_eq512_Kres (M : ℕ) (hM : 3 ≤ M) {a h s : ℝ} (ha : 0 < a) (hh : 0 < h) (hs : 0 < s) :
    (Real.sqrt (4 * a ^ 2 + h ^ 2 / s ^ 2) - 2 * a) / h ^ 2 ≤ Kres M (a / h) s / h := by
  obtain ⟨hν, hsq⟩ := nuOfS_spec ha hh hs
  have ht : 0 ≤ a / h := (div_pos ha hh).le
  have hM0 : 0 < M := by omega
  have hR : s ≤ Rres M (a / h) (h * nuOfS a h s) := by
    have := Rres_ge_lattice M hM ha hh hν
    rwa [hsq, inv_inv] at this
  have hK : h * nuOfS a h s ≤ Kres M (a / h) s := by
    by_contra hlt
    rw [not_le] at hlt
    have := Rres_strictAntiOn M hM0 ht (mem_Ioi.mpr (Kres_pos M hM0 ht hs)) (mem_Ioi.mpr (mul_pos hh hν)) hlt
    rw [Rres_Kres M hM0 ht hs] at this
    linarith
  rw [le_div_iff₀ hh]
  change nuOfS a h s * h ≤ _
  linarith

/-- **SD (5.13)** (node `SD:eq5.13`): for every cycle with `M ≥ 3` and `g > 0`,
`inf_{s>0} [K_h(s)/(2h) + 2sg] ≥ (3/2) a^{−1/3} g^{2/3} (1 + 3h²g^{2/3}/(4a^{4/3}))^{−1/3}`. -/
theorem P5b_eq513 (M : ℕ) (hM : 3 ≤ M) {a h g : ℝ} (ha : 0 < a) (hh : 0 < h) (hg : 0 < g) :
    3 / 2 * a ^ (-(1 / 3) : ℝ) * g ^ (2 / 3 : ℝ) * (1 + 3 * h ^ 2 * g ^ (2 / 3 : ℝ) / (4 * a ^ (4 / 3 : ℝ))) ^ (-(1 / 3) : ℝ)
      ≤ ⨅ s : Set.Ioi (0 : ℝ), Kres M (a / h) s / (2 * h) + 2 * (s : ℝ) * g := by
  refine le_ciInf fun s => ?_
  obtain ⟨s, hs⟩ := s
  have hs' : 0 < s := hs
  obtain ⟨hν, hsq⟩ := nuOfS_spec ha hh hs'
  have hK := P5b_eq512_Kres M hM ha hh hs'
  have hpt := edgeLower_pointwise (h := h) ha hg hν
  rw [hsq] at hpt
  have e1 : Kres M (a / h) s / (2 * h) = Kres M (a / h) s / h / 2 := by field_simp
  have e2 : 2 * g / s⁻¹ = 2 * s * g := by field_simp
  simp only
  change (Real.sqrt (4 * a ^ 2 + h ^ 2 / s ^ 2) - 2 * a) / h ^ 2 ≤ _ at hK
  change _ ≤ nuOfS a h s / 2 + _ at hpt
  rw [e2] at hpt
  rw [e1]
  have : nuOfS a h s ≤ Kres M (a / h) s / h := hK
  linarith

/-- **P5b** (SD (5.11)–(5.13)): the resolvent comparison and the pointwise infimum, in the edge form
`𝖾(4hg)/(2h) = inf_{s>0} [K_h(s)/(2h) + 2sg]` (H1). Headline copied verbatim from the probe. -/
theorem P_P5b_edge_lower (M : ℕ) (hM : 3 ≤ M) {a h g : ℝ} (ha : 0 < a) (hh : 0 < h) (hg : 0 < g) :
    3 / 2 * a ^ (-(1 / 3) : ℝ) * g ^ (2 / 3 : ℝ) * (1 + 3 * h ^ 2 * g ^ (2 / 3 : ℝ) / (4 * a ^ (4 / 3 : ℝ))) ^ (-(1 / 3) : ℝ)
      ≤ edgeFn M (a / h) (4 * h * g) / (2 * h) := by
  rw [← iInf_Kres_div_add_eq_edgeFn M (by omega) (div_pos ha hh).le hh g]
  exact P5b_eq513 M hM ha hh hg

end LFPPSmallDisorder

