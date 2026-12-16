(** OpenAI (2026), Proposition 5.4. Algebra at a reset.
    Divide the comparison by the moment coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessReset.
Variable R : realType.
Variables (I D H U Z f Y R0 dI dU error : R).
Variables (u w p h : R).
Local Notation r := (1+w*h).
Local Notation c := (4*r-2).
Local Notation drift := ((u+h)*dI-2*h*I-dU-(u+p)*f).
Local Notation price := (10*H+error).

(** Source for [aer_excess_radial_use]: blueprint eq:ex:radial-bound.
    The two tilt inequalities involve the same flux. *)
Lemma aer_excess_radial_use s F :
    0 <= w -> 2*D <= 2*s^+2*F+price ->
    4*w*s^+2*F <= R0+4*w^+2*U ->
    4*w*D <= R0+4*w^+2*U+2*w*price.
Proof.
move=> wn flux bound.
have le := ler_wpM2l (mulr_ge0 (ler0n R 2) wn) flux.
have eqn : 2*w*(2*s^+2*F+price) = 4*w*s^+2*F+2*w*price by ring.
have id : 2*w*(2*D) = 4*w*D by ring.
by rewrite id eqn in le; lra.
Qed.

Local Lemma excess_reset_radial v :
    0 <= v -> v*w = r -> r <= 9/8 -> 0 <= price ->
    f+Y+R0 <= dI -> dU <= 2*D+price ->
    4*w*D <= R0+4*w^+2*U+2*w*price ->
    v*(f+Y)+c*D-4*r*(w*U)-4*price <= v*dI-dU.
Proof.
move=> vn id0 cap pn low up radial.
have paid := ler_wpM2l vn radial.
have div := ler_wpM2l vn low.
have cost := ler_wpM2r pn cap.
have a : v*(4*w*D) = 4*r*D by rewrite -id0; ring.
have b : v*(R0+4*w^+2*U+2*w*price) =
    v*R0+4*r*(w*U)+2*(r*price) by rewrite -id0; ring.
rewrite a b in paid.
have le : v*(f+Y)+(4*r*D-2*D)-4*r*(w*U)-4*price <= v*dI-dU.
  rewrite mulrDr in div.
  rewrite -[4*r*D]mulrA in paid *.
  lra.
by rewrite [c*D]mulrBl.
Qed.

(** Source for [aer_excess_reset]: blueprint eq:ex:reset-algebra.
    The lower tangent to the envelope has slope dI. The
    nonnegative reference contribution Y is retained until
    its coefficient has been checked. *)
Theorem aer_excess_reset :
    0 <= H -> 0 <= Y -> 0 <= error -> 16 <= u -> u*w = 1 ->
    -1/8 <= h <= 1/8 -> 7/8 <= r <= 9/8 ->
    w*U = I-(1+w* p)*Z ->
    f+Y+R0 <= dI -> 2*I-error <= D+Y+f ->
    dU <= 2*D+price -> 4*w*D <= R0+4*w^+2*U+2*w*price ->
    (4*w-2)*h*I+4*r*(1+w* p)*Z+(h-c-p)*f-40*H-7*error <= drift.
Proof.
move=> hn yn en big inv /andP[hl hh] /andP[rl rh] same low lower up radial.
have vn : 0 <= u+h by lra.
have eqn : (u+h)*w = r by rewrite mulrDl inv [h*w]mulrC.
have pn := addr_ge0 (mulr_ge0 (ler0n R 10) hn) en.
have le := @excess_reset_radial (u+h) vn eqn rh pn low up radial.
have cp : 0 <= c by lra.
have cv : c <= u+h by lra.
have cy := ler_wpM2r yn cv.
have cr : c <= 3 by lra.
have ce := ler_wpM2r en cr.
have src := ler_wpM2l cp lower.
have adj : c*(2*I)-3*error <= c*D+(u+h)*Y+c*f.
  rewrite [c*(2*I-error)]mulrBr [c*(D+Y+f)]mulrDr [c*(D+Y)]mulrDr in src.
  lra.
rewrite same in le.
pose Q := 4*r*(I-(1+w* p)*Z).
have bound : c*(2*I)-3*error+(u+h)*f-c*f-Q-4*price-2*h*I-(u+p)*f <= drift.
  rewrite [(u+h)*(f+Y)]mulrDr in le.
  rewrite /Q; lra.
apply: (le_trans _ bound).
by rewrite /Q le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End ExcessReset.
