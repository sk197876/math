(** OpenAI (2026), Lemma 7.2. The constants in the change of radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialPrices.
Variable R : realType.
Variable m : nat.
Local Notation rho := (1/4096:R).
Local Notation alpha := (rho/1024).
Local Notation beta := (8*rho).

(** Source for [aer_failure_radial_constant]: blueprint eq:ce:limitfrequency.
    The price covers the change of volume at both endpoints. *)
Definition aer_failure_radial_constant := 2+8/alpha^+m.

(** Source for [aer_failure_radial_constant_ge]: blueprint eq:ce:limitfrequency. *)
Lemma aer_failure_radial_constant_ge : 2 <= aer_failure_radial_constant.
Proof.
rewrite /aer_failure_radial_constant lerDl.
have rp : 0 < rho by rewrite divr_gt0 ?ltr0n ?ltr01.
have ap : 0 < alpha by rewrite divr_gt0 ?ltr0n.
exact (divr_ge0 (ler0n R 8) (ltW (exprn_gt0 m ap))).
Qed.

(** Source for [aer_failure_radial_homothety]: blueprint eq:ce:limitfrequency.
    The plain moments use the fitting radius for both centres.
    The weighted moments use the radius in their kernel. *)
Lemma aer_failure_radial_homothety (loR hiR ell X Y A B : R) :
  0 < loR -> 0 < hiR <= 1 ->
  0 < ell -> 0 <= X -> 0 <= Y ->
  (1/2)*(X* ell^+m) <= B -> A <= 8*(Y* ell^+m) ->
  X <= (2+8/loR^+m) * (((hiR* ell)^+m)^-1 * B) /\
  ((loR* ell)^+m)^-1 * A <= (2+8/loR^+m) * Y.
Proof.
move=> pp /andP[bp b1] ep xn yn lo hi.
have en := ltW ep.
have am := exprn_gt0 m pp.
have bm := exprn_gt0 m (mulr_gt0 bp ep).
have em := exprn_gt0 m ep.
have sn := ltW (mulr_gt0 bp ep).
have sq := lerXn2r m sn en (ler_piMl en b1).
have k : 2 <= 2+8/loR^+m.
  rewrite lerDl; exact (divr_ge0 (ler0n R 8) (ltW am)).
split.
- have xb := ler_wpM2l xn sq.
  have bn := le_trans (mulr_ge0 (divr_ge0 ler01 (ler0n R 2)) (mulr_ge0 xn (ltW em))) lo.
  have bn' : 0 <= ((hiR* ell)^+m)^-1 by rewrite invr_ge0; exact: ltW.
  apply: le_trans _ (ler_wpM2r (mulr_ge0 bn' bn) k).
  rewrite [_^-1*B]mulrC mulrA ler_pdivlMr //.
  by apply: le_trans xb _; clear -lo; lra.
have price : 8/loR^+m <= 2+8/loR^+m by rewrite lerDr ler0n.
apply: le_trans _ (ler_wpM2r yn price).
by rewrite [leLHS]mulrC ler_pdivrMr ?exprn_gt0 ?mulr_gt0 // exprMn
  [leRHS]mulrACA divfK ?gt_eqF.
Qed.

(** Source for [aer_failure_radial_relatives]: blueprint eq:ce:limitfrequency.
    The larger relative radius is bounded by one. *)
Lemma aer_failure_radial_relatives : 0 < rho /\ beta <= 1.
Proof.
split; first by rewrite divr_gt0 ?ltr0n ?ltr01.
by rewrite mulrA mulr1 ler_pdivrMr ?ltr0n // mul1r ler_nat.
Qed.
(** Source for [aer_failure_radial_room]: blueprint eq:ce:limitfrequency.
    The distance between the centres costs at most two
    of the smaller radii. *)
Lemma aer_failure_radial_room (u v : R) :
  0 < u -> v <= 2*u -> v+u <= 3*(8*u)/4.
Proof. by move=> pu uv; lra. Qed.
End FailureRadialPrices.
