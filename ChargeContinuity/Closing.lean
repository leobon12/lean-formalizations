import ChargeContinuity.SkelSJoin7
import ChargeContinuity.SkelSNdCheck
import ChargeContinuity.SkelRCheck
import ChargeContinuity.SkelQMain
import ChargeContinuity.SkelQTrans
import ChargeContinuity.C8Close
import ChargeContinuity.C11Close
import ChargeContinuity.C9Close
import ChargeContinuity.X2Close
import ChargeContinuity.D7All
import ChargeContinuity.D9All
import ChargeContinuity.S1
import ChargeContinuity.S2Cl
import ChargeContinuity.S4a
import ChargeContinuity.S5
import ChargeContinuity.S6aClose
import ChargeContinuity.S6b
import ChargeContinuity.S6cClose
import ChargeContinuity.S7
import ChargeContinuity.S8Main
import ChargeContinuity.S9b
import ChargeContinuity.S10d
import ChargeContinuity.U1
import ChargeContinuity.U2
import ChargeContinuity.U3a
import ChargeContinuity.Q1
import ChargeContinuity.Q2a
import ChargeContinuity.Q2b
import ChargeContinuity.Q5a
import ChargeContinuity.Q5b
import ChargeContinuity.Q5c
import ChargeContinuity.Q6
import ChargeContinuity.SkelQ6Seam
import ChargeContinuity.Q7
import ChargeContinuity.Q8
import ChargeContinuity.Q9
import ChargeContinuity.Q10a
import ChargeContinuity.R1
import ChargeContinuity.R2b
import ChargeContinuity.R3
import ChargeContinuity.R4
import ChargeContinuity.R5
import ChargeContinuity.R6

/-!
# The whole proof from Theorem 7.2

`Close.open_of9`: Theorem 7.2 (`StR9`) implies everything that is used in Sections 8 and 9; Theorem 7.2 itself is in `Proofs`. `Close.c11`, `Close.x2`: Proposition 3.1 and
uniform joining on compact sets of parameters. `Close.b7`: Proposition 2.2, continuity of the exponent. `Close.p6`: Proposition 5.2. `Close.q10`: Proposition 6.1.
-/

set_option autoImplicit false
noncomputable section

namespace ChargeContinuity.Close
open ChargeContinuity.Skel PositiveQMetric

variable {d : ℕ} [NeZero d]

theorem c11 : StC11 d := C11.main' (C8.closed_m d) (C9.closed d) fun K => B5.main (B3.main K)
theorem x2 (hd : 2 ≤ d) : StX2 d := X2.main_c11 hd c11
theorem b7 (K : NoiseKernel d) : StB7 d K := B7.main (B5.main (B3.main K)) (B6.main (B5.main (B3.main K)))
theorem p6 (hd : 2 ≤ d) (K : NoiseKernel d) : StP6 K :=
  have h4 : StP4 K := P4.main hd (b7 K) (D1.closed hd) (D4.closed hd)
  P6.main hd K (P2.main hd K (b7 K) (B9.main K) (D1.closed hd)) h4 (P5.main hd (D6.main hd) h4 (b7 K)) (D1.closed hd) (b7 K)

theorem q10 (hd : 2 ≤ d) (K : NoiseKernel d) (h4 : StQ4 K) : StQ10 K :=
  q10_of hd (q10u_of (Q1.main hd K) (Q2a.main hd) (Q2b.main hd (D9.closed hd)) h4 (Q5a.main hd K) (Q5b.main hd K) (Q5c.main hd) (stQ6 d) (Q7.main (by omega)) (Q8.main hd K) (Q9.main hd K)) (Q10a.main K)

theorem open_of9 (hd : 2 ≤ d) (h9 : StR9 d) : SkelS.Open d where
  a4 := SkelS.ndA4 hd fun K => A4u.main K
  b7 := SkelS.ndB7 hd fun K => b7 K
  c11 := c11
  d7w := D7.main_w d
  d7c := (D7.closed_c hd)
  s1 := S1.main (fun K => p6 hd K) h9
  s2 := S2.main_closed hd h9
  s4a := S4a.main hd
  s5 := S5.main hd (S4a.main hd)
  s6b := S6b.main hd (S6a.closed hd)
  s6c := S6c.closed hd
  s8 := S8.main d (S7.main d)
  s9b := S9b.main
  s10d := S10d.main d
  u2 := U2.main (U1.closed hd)
  u3a := U3a.main hd

end ChargeContinuity.Close
