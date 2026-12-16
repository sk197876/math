(** OpenAI (2026), Section 5.3.
    Apply the estimates to simultaneous errors from a single
    pair of Gaussian stationarity tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From OpenAI2026aer Require Import NormalErrorFactor ExcessGeometric
  ExcessGeometricHeight ExcessGeometricTotal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessCurvedError.
Variable R : realType.
Variables (n : nat) (s g a j w b t u v : R).
Local Notation e := (j+w).
Local Notation U := (aer_excess_geometric_budget s g a e b t).
Local Notation K := (@aer_excess_geometric_constant R n).
Hypotheses (sp : 0 < s) (s1 : s <= 1) (gn : 0 <= g)
  (an : 0 <= a) (a1 : a <= s^+2) (jn : 0 <= j) (wn : 0 <= w) (tn : 0 <= t)
  (un : 0 <= u) (vn : 0 <= v) (v2 : v <= 2) (sq : v^+2 <= 4*a)
  (hi : g*(1+u^+2) <= b).
Variables l k d c d0 B r h : R.
Local Notation shear := (4*d+2*k*r).
Hypotheses (lp : 0 < l) (kn : 0 <= k) (dn : 0 <= d <= B)
  (b1 : B <= 1) (rn : 0 <= r) (hn : 0 <= h) (re : r^+2 <= w) (he : h^+2 <= w)
  (cp : 0 <= c) (small : c*(l+r) <= B) (size : 8*d0 * l <= B) (short : shear <= B).
Variables (y D A H M L Q J : R).
Hypotheses (field : y = s*u*g) (cap : y <= 5*g) (dd : 0 <= D <= b+t)
  (point : A <= 2 * l*y) (space : H <= D+6*d*(y+D))
  (ml : 0 <= M <= Num.sqrt j) (der : L <= 12)
  (q0 : 0 <= Q) (q1 : Q <= t+g/s*u) (jp : 0 <= J) (js : J * l <= B).

(** Source for [aer_excess_curved_error]: blueprint
    eq:lt:horizontal-height-error and eq:lt:normal-error.
    The hypothesis involving B is first order in the size
    of the chart over the parent. *)
Theorem aer_excess_curved_error (R0 R1 R2 R3 : R) :
    `|R0| <= c*(l+r)*(e*(H+l^-1*A)) +
      (n%:R*(2*d*y)+6*d*(y+D)*j) ->
    `|R1| <= v*((8*d0 * l*Num.sqrt w+(d+2*k*r)*Num.sqrt j)*y) ->
    `|R2| <= J*aer_normal_test_error l v L r j h ->
    `|R3| <= shear*v*M*Q ->
    `|a*R0+R1|+s^+2* `|g*R2+R3| <= K*B*U.
Proof.
move=> err0 err1 err2 err3.
have sn := ltW sp.
have en := addr_ge0 jn wn.
have je : j <= e by rewrite lerDl.
have we : w <= e by rewrite lerDr.
have gb := le_trans
  (ler_peMr gn (ltac:(by rewrite lerDl sqr_ge0) : 1 <= 1+u^+2)) hi.
have yn : 0 <= y by rewrite field mulr_ge0 // mulr_ge0.
have yb : y <= b.
  apply: (le_trans _ hi).
  rewrite field [g*(_+_)]mulrC; apply: (ler_wpM2r gn).
  apply: (le_trans (ler_piMl un s1)); by have := sqr_ge0 (u-1); nra.
have [dpos db] := andP dn.
have bn := le_trans dpos db.
have d1 := le_trans db b1.
have [d2 d3] := andP dd.
have density := @aer_excess_field_density R b t tn l d y D A H lp
  (introT andP (conj dpos d1)) yn yb d2 d3 point space.
have ch := mulr_ge0 cp (addr_ge0 (ltW lp) rn).
have first := @aer_excess_horizontal_value R s g a e b t gn an a1 en gb tn
  n y D R0 (c*(l+r)) d B (H+l^-1*A) j bn dn yn yb cap d2 d3 jn je ch small
  density err0.
have jl : Num.sqrt j^+2 <= e by rewrite sqr_sqrtr.
have wl : Num.sqrt w^+2 <= e by rewrite sqr_sqrtr.
have short0 : d+2*k*r <= B.
  apply: (le_trans _ short); rewrite lerD2r; apply: (ler_peMl dpos); by rewrite ler1n.
rewrite field in err1.
have second := @aer_excess_horizontal_gradient R s g a e b t sn gn an en gb tn
  u v B un vn sq bn hi (Num.sqrt w) (Num.sqrt j) (8*d0 * l) (d+2*k*r) R1
  (sqrtr_ge0 _) wl (sqrtr_ge0 _) jl size short0 err1.
have third := @aer_excess_vertical_trace R s g a e b t sn s1 gn an en gb tn
  v B v2 sq bn l L r j h J R2 (ltW lp) jp js der rn (le_trans re we)
  hn (le_trans he we) jn je err2.
have [mn mh] := andP ml.
have me := le_trans (lerXn2r 2 mn (sqrtr_ge0 j) mh) jl.
have sp0 : 0 <= shear :=
  addr_ge0 (mulr_ge0 (ler0n R 4) dpos) (mulr_ge0 (mulr_ge0 (ler0n R 2) kn) rn).
have last := @aer_excess_vertical_gradient R s g a e b t gn an en gb tn
  u v B un vn v2 sq bn hi M shear Q R3 sp mn me (introT andP (conj sp0 short)) q0 q1 err3.
have [up _ _ _ _] := @aer_excess_budget_order R s g a e b t gn an en gb tn.
exact (@aer_excess_geometric_total R n s g a e b t B R0 R1 R2 R3
  gn bn up first second third last).
Qed.
End ExcessCurvedError.
