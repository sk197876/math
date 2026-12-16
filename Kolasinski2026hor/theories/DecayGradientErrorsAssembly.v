(** Kolasiński, Lemma 9.17. Add the two on-fibre estimates, the
    estimates over the holes, and the sheet estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DecayGradientErrorsAssembly.
Variables (R : realType) (k Q : nat).
Variables s C1 xi psi7 psi10 I7 I10 J : R.
Local Notation scale n := ((2:R)^+n).
Local Notation error := (s^+k*xi^+2).
Local Notation holes := (4*k%:R*C1*error).
Local Notation tilt_constant := (2*k%:R*Q%:R).

Theorem mk2_9_17_gradient_errors_sum :
  (0 < Q)%N -> 0 < s -> 0 <= psi7 <= xi -> 0 <= psi10 <= xi ->
  I7 <= tilt_constant*(scale 6*s)^+k*psi7^+2+holes ->
  I10 <= tilt_constant*(scale 9*s)^+k*psi10^+2+holes ->
  J <= 2*k%:R*(scale 9*s)^+k*psi10^+2 ->
  I7+I10+J <= (scale (9*k+3)%N*k%:R*Q%:R+8*k%:R*C1)*error.
Proof.
move=> Q0 s0 /andP[psi70 psi7_xi] /andP[psi100 psi10_xi] bound7 bound10 bound_sheets.
have xi0 : 0 <= xi := le_trans psi70 psi7_xi.
have psi7_sq := lerXn2r 2 psi70 xi0 psi7_xi.
have psi10_sq := lerXn2r 2 psi100 xi0 psi10_xi.
have scales0 n : 0 <= scale n*s := mulr_ge0 (exprn_ge0 n (ler0n R 2)) (ltW s0).
have power6_le9 : (scale 6*s)^+k <= (scale 9*s)^+k.
  have scale_le : scale 6 <= scale 9 := ler_weXn2l (ler1n R 2) (isT : (6 <= 9)%N).
  have size_le : scale 6*s <= scale 9*s := ler_wpM2r (ltW s0) scale_le.
  exact: (@lerXn2r R k (scale 6*s) (scale 9*s) (scales0 6) (scales0 9) size_le).
have two_k0 : 0 <= 2*k%:R := mulr_ge0 (ler0n R 2) (ler0n R k).
have tilt0 : 0 <= tilt_constant := mulr_ge0 two_k0 (ler0n R Q).
have mass0 : 0 <= (scale 9*s)^+k := exprn_ge0 k (scales0 9).
pose mass := (scale 9*s)^+k*xi^+2.
have mass_nonnegative : 0 <= mass := mulr_ge0 mass0 (sqr_ge0 _).
have squared7 : tilt_constant*(scale 6*s)^+k*psi7^+2 <= tilt_constant*mass.
  have size : (scale 6*s)^+k*psi7^+2 <= mass :=
    le_trans (ler_wpM2r (sqr_ge0 _) power6_le9) (ler_wpM2l mass0 psi7_sq).
  have scaled := ler_wpM2l tilt0 size.
  by rewrite (mulrA tilt_constant ((scale 6*s)^+k) (psi7^+2)) in scaled.
have squared10 : tilt_constant*(scale 9*s)^+k*psi10^+2 <= tilt_constant*mass.
  have size : (scale 9*s)^+k*psi10^+2 <= mass := ler_wpM2l mass0 psi10_sq.
  have scaled := ler_wpM2l tilt0 size.
  by rewrite (mulrA tilt_constant ((scale 9*s)^+k) (psi10^+2)) in scaled.
have square_sheets : 2*k%:R*(scale 9*s)^+k*psi10^+2 <= tilt_constant*mass.
  rewrite -(mulrA (2*k%:R) ((scale 9*s)^+k) (psi10^+2)).
  have size : (1:R) <= Q%:R by rewrite ler1n.
  have coefficient := ler_wpM2l two_k0 size.
  rewrite mulr1 in coefficient.
  have first : (2*k%:R)*((scale 9*s)^+k*psi10^+2) <= (2*k%:R)*mass :=
    ler_wpM2l two_k0 (ler_wpM2l mass0 psi10_sq).
  exact: (le_trans first (ler_wpM2r mass_nonnegative coefficient)).
have combined := lerD (lerD (le_trans bound7 (lerD squared7 (lexx holes)))
  (le_trans bound10 (lerD squared10 (lexx holes)))) (le_trans bound_sheets square_sheets).
have looser : tilt_constant*mass+holes+(tilt_constant*mass+holes)+tilt_constant*mass <=
    4*(tilt_constant*mass)+2*holes.
  pose a := tilt_constant*mass.
  pose b := holes.
  have sum : a+b+(a+b)+a = 3*a+2*b by ring.
  change (a+b+(a+b)+a <= 4*a+2*b).
  rewrite sum lerD2r.
  have three_le_four : (3:R) <= 4 by rewrite ler_nat.
  have a0 : 0 <= a := mulr_ge0 tilt0 mass_nonnegative.
  exact: (@ler_wpM2r R a a0 3 4 three_le_four).
have factor : 4*(tilt_constant*mass)+2*holes =
    (scale (9*k+3)%N*k%:R*Q%:R+8*k%:R*C1)*error.
  rewrite /mass exprMn -exprM exprD.
  have eight : scale 3 = 8 by rewrite !exprS expr0; ring.
  rewrite eight; ring.
by rewrite -factor; exact: le_trans combined looser.
Qed.

End DecayGradientErrorsAssembly.
