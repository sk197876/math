(** OpenAI (2026), Lemma 7.2. The four errors in the moment inequalities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From OpenAI2026aer Require Import NormalError HorizontalError FailureMoments.
From OpenAI2026aer Require Import FailureRadialScale.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialPayment.
Variable R : realType.
Variables (m n : nat) (k C A V a : R).
Local Notation lc := (aer_trace_coefficient (m%:R:R) k).
Local Notation hc := (@aer_horizontal_constant R m k).
Local Notation B := (1+k^+2).
Local Notation ec := (@aer_horizontal_tilt_coefficient R m k B).
Local Notation tc := (26*k+4*k^+2).
Local Notation cost := (3*k*Num.sqrt (m%:R:R)).
Local Notation pc := ((n%:R+8)*k^+2).
Local Notation ce := (4*k*B+(hc+B)).
Local Notation cs := (C*V+a^-1).
Local Notation cn := (lc*V+2*k*A).
Local Notation cx := (pc*A+hc*V+ce*A+cost*(32*A+8*V)).
Local Notation ch := (m%:R*tc*(8*V)+(6*k+k^+2)*(48*V)+192*A).
Variables (u b ell r d : R).
Local Notation W := (b^+2* ell^+2* ell^+m).
Local Notation T := (V*W).
Local Notation outer := (A*b^+2* ell^+m).
Hypotheses (kn : 0 <= k) (cp : 0 < C) (an : 0 <= A)
  (vn : 0 <= V) (ap : 0 < a) (up : 0 < u <= 1)
  (ep : 0 < ell <= u) (rr : a* ell <= r <= ell) (dd : 0 <= d <= u).
Variables (H J N L U R0 : R).
Local Notation signed := (C*L+(r^+2/a)*(u*b^+2* ell^+m)).
Local Notation normal := (lc*L+2*k*(d*r)*N).
Local Notation horizontal :=
  (pc*r^+4*outer+hc*L+ec d r*N+cost*r*Num.sqrt (R0*H)).
Local Notation height :=
  (m%:R*tc*r*H+(6*k*d*r+(k*r)^+2)*J+192*d^+2*r^+2*U).

(** Source for [aer_failure_radial_payment]: blueprint eq:ce:limitidentities.
    The price of each error is at most a fixed multiple of u
    times the volume and the square of the height scale. *)
Theorem aer_failure_radial_payment :
  0 <= H -> 0 <= J -> 0 <= N -> 0 <= R0 ->
  N <= r^+2*U -> R0 <= 32*r^+2*U ->
  H <= 8*T -> J <= 48*T -> L <= r^+2*T -> U <= outer ->
  [ /\ signed <= cs*(u*W), normal <= cn*(u*W),
    horizontal <= cx*(u*W) & height <= ch*(u*W) ].
Proof.
move=> hn jn nn rn home radial high highest ref raw.
have [/andP[rp ru] r2 d2 [wn tilt fourth] [l0 source]] :=
  @aer_failure_radial_scale R m A V a u b ell r d an vn ap up ep rr dd.
have [dn du] := andP dd.
have un := ltW (andP up).1.
have dr := le_trans (ler_piMl (ltW rp) (le_trans du (andP up).2)) ru.
have tn := le_trans nn home.
have paid := le_trans (ler_wpM2l (sqr_ge0 r) raw) tilt.
have caps := le_trans home paid.
have rc : R0 <= 32*A*W.
  rewrite -mulrA.
  by apply: le_trans radial _; rewrite -mulrA; exact (ler_wpM2l (ler0n R 32) paid).
have lc0 : 0 <= lc by rewrite /aer_trace_coefficient addr_ge0 ?mulr_ge0 ?sqr_ge0 ?ler0n.
have hc0 := @aer_horizontal_constant_nonnegative R m k kn.
have lb := le_trans ref l0.
have hh : H <= 8*V*W by rewrite -mulrA.
have jj : J <= 48*V*W by rewrite -mulrA.
have bb : 0 <= B by rewrite addr_ge0 ?ler01 ?sqr_ge0.
have k2 := mulr_ge0 (ler0n R 2) kn.
have k6 := mulr_ge0 (ler0n R 6) kn.
have pc0 : 0 <= pc by rewrite mulr_ge0 ?addr_ge0 ?ler0n ?sqr_ge0.
have cost0 : 0 <= cost by rewrite !mulr_ge0 ?ler0n ?sqrtr_ge0.
have mt : 0 <= m%:R*tc.
  by rewrite !mulr_ge0 ?addr_ge0 ?mulr_ge0 ?ler0n ?sqr_ge0.
have large : 0 <= ec d r.
  exact (addr_ge0 (mulr_ge0 (mulr_ge0 (mulr_ge0
    (mulr_ge0 (ler0n R 4) kn) bb) dn) (ltW rp))
    (mulr_ge0 (addr_ge0 hc0 bb) (sqr_ge0 r))).
have ec0 : ec d r <= ce*u.
  rewrite /aer_horizontal_tilt_coefficient [leRHS]mulrDl -[4*k*B*d*r]mulrA.
  exact (lerD (ler_wpM2l (mulr_ge0 (mulr_ge0 (ler0n R 4) kn) bb) dr)
    (ler_wpM2l (addr_ge0 hc0 bb) r2)).
have bend : 0 <= 6*k*d*r+(k*r)^+2.
  exact (addr_ge0 (mulr_ge0 (mulr_ge0 k6 dn) (ltW rp)) (sqr_ge0 _)).
have bent : 6*k*d*r+(k*r)^+2 <= (6*k+k^+2)*u.
  rewrite -[6*k*d*r]mulrA exprMn [leRHS]mulrDl.
  exact (lerD (ler_wpM2l k6 dr) (ler_wpM2l (sqr_ge0 _) r2)).
have cr : Num.sqrt (R0*H) <= (32*A+8*V)*W.
  by rewrite [leRHS]mulrDl; exact (le_trans (aer_failure_radial_root rn hn) (lerD rc hh)).
split.
- rewrite [leRHS]mulrDl -[C*V*(u*W)]mulrA.
  exact (lerD (ler_wpM2l (ltW cp) lb) source).
- rewrite [leRHS]mulrDl -[lc*V*(u*W)]mulrA.
  exact (lerD (ler_wpM2l lc0 lb)
    (aer_failure_radial_multiply (mulr_ge0 k2 (mulr_ge0 dn (ltW rp))) nn
      (ler_wpM2l k2 dr) caps)).
- rewrite [leRHS]mulrDl [(pc*A+hc*V+ce*A)*(u*W)]mulrDl
    [(pc*A+hc*V)*(u*W)]mulrDl.
  apply: lerD; last exact (aer_failure_radial_multiply (mulr_ge0 cost0 (ltW rp))
    (sqrtr_ge0 _) (ler_wpM2l cost0 ru) cr).
  apply: lerD; last exact (aer_failure_radial_multiply large nn ec0 caps).
  rewrite -[pc*r^+4*outer]mulrA -[pc*A*(u*W)]mulrA -[hc*V*(u*W)]mulrA.
  exact (lerD (ler_wpM2l pc0 fourth) (ler_wpM2l hc0 lb)).
rewrite [leRHS]mulrDl [(m%:R*tc*(8*V)+(6*k+k^+2)*(48*V))*(u*W)]mulrDl.
apply: lerD.
- exact (lerD (aer_failure_radial_multiply (mulr_ge0 mt (ltW rp)) hn
    (ler_wpM2l mt ru) hh) (aer_failure_radial_multiply bend jn bent jj)).
rewrite -[192*d^+2*r^+2*U]mulrA -[192*d^+2*_]mulrA -[192*A*(u*W)]mulrA
  [A*(u*W)]mulrCA.
exact (ler_wpM2l (ler0n R 192) (ler_pM (sqr_ge0 _) tn d2 paid)).
Qed.
End FailureRadialPayment.
