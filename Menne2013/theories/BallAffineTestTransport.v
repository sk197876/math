(** Menne (2013), Theorem 3.2, p. 722. Transport compact
    vector tests with the normalisation that composes the
    first derivative without an additional scalar. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm HilbertFormCompactness InnerNormedTopology InnerMetric NormOpenDomainLaws CurrentMapDifferential
  EllipticSystemForms EllipticTestExtension.
From Giusti2003 Require Import InteriorAffineBallMeasure.
From Giusti2003 Require Import InteriorNormalizedAffineTest.
From Menne2013 Require Import BallAffineIntegralTransport.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallAffineTestTransport.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Variables (a : X) (r : R).
Hypothesis hr : 0 < r.
Local Notation f := (@giusti_10_35_ball_coordinate R m a r).
Local Notation g := (@giusti_10_35_ball_coordinate_inverse R m a r).
Local Notation B := [set x : T | NX (x-(0:T)) < 1].
Local Notation U := [set x : T | NX (x-a) < r].
Local Notation hB := (@norm_open_ball_domain_interior R X NX GX (0:T) 1).
Local Notation hU := (@norm_open_ball_domain_interior R X NX GX a r).
Local Notation D W phi := (@current_map_differential R m k W phi).
Local Notation pi theta := (fun x : X => r^-1*:theta (f x)).
Local Notation push theta := (fun x : X => r*:theta (g x)).

Theorem menne_3_2_ball_affine_test_to_unit (theta : X -> Y) :
  is_elliptic_system_test U theta ->
  is_elliptic_system_test B (pi theta) /\ forall x, B x -> D B (pi theta) x = D U theta (f x).
Proof.
exact: (@giusti_10_35_normalized_affine_compact_test R m k U B a r (lt0r_neq0 hr) hB
  (@menne_3_2_ball_affine_membership R m a r hr) theta).
Qed.

Theorem menne_3_2_ball_affine_test_to_original (theta : X -> Y) :
  is_elliptic_system_test B theta ->
  is_elliptic_system_test U (push theta) /\ forall x, U x -> D setT (push theta) x = D setT theta (g x).
Proof.
move=> hTheta.
have eG : (fun x : T => -(r^-1*:a)+r^-1*:x)=g.
  by apply: funext=> x; rewrite /g scalerBr addrC.
have hg x : U x <-> B (g x).
  have h := @menne_3_2_ball_affine_membership R m a r hr (g x).
  by rewrite (@giusti_10_35_ball_coordinate_inverse_cancel R m a r hr x) in h; exact: iff_sym h.
have hp x : U x <-> B (-(r^-1*:a)+r^-1*:x).
  change (U x <-> B ((fun y : T => -(r^-1*:a)+r^-1*:y) x)).
  by rewrite eG; exact: hg.
have [hPush hDiff] := @giusti_10_35_normalized_affine_compact_test R m k B U
  (-(r^-1*:a)) r^-1 ltac:(by rewrite invr_eq0 (lt0r_neq0 hr)) hU hp theta hTheta.
have eP : (fun y : X => (r^-1)^-1*:theta (-(r^-1*:a)+r^-1*:y)) = push theta.
  apply: funext=> x; rewrite invrK.
  by change (r*:theta ((fun y : T => -(r^-1*:a)+r^-1*:y) x)=r*:theta (g x)); rewrite eG.
rewrite eP in hPush hDiff.
split; first exact hPush.
move=> x hx.
rewrite (@elliptic_test_restricted_gradient R m k U _ hPush).1 // hDiff //.
have ex : -(r^-1*:a)+r^-1*:x=g x := congr1 (fun t : T -> T => t x) eG.
rewrite ex.
by rewrite (@elliptic_test_restricted_gradient R m k B theta hTheta).1 //; exact: (hg x).1 hx.
Qed.
End BallAffineTestTransport.
