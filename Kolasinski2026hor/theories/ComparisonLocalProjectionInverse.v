(** Kolasiński, graph-chart step in Lemma 10.13(2). Invert the
    projected parametrisation in an interior ball on which all
    differentials remain invertible. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology NormDifferentialUP
  NormRegularity NormRegularityOperations NormClassOneUP NormClassOneRestriction NormOpenDomainLaws
  NormDiffeomorphismUP NormLocalDiffeomorphism FiniteLinearInverseField EuclideanOwnNormCompleteness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonLocalProjectionInverse.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation basis := (@coordinate_basisP R m).
Local Notation onorm := (@euclidean_operator_norm R m m).
Variables (A : set E) (F : E -> E) (D : E -> Hom E E) (a : E).

Theorem mk2_10_13_local_projection_inverse (k : nat) :
  norm_class hN hN A F k -> is_norm_class_one_field N N A F D -> A a -> injective (D a) ->
  exists (r : R) (G : E -> E), 0 < r /\
    let O := [set x : E | N (x-a)<r] in
    O `<=` A /\ is_norm_diffeomorphism hN hN O (F @` O) F G k.
Proof.
move=> smooth regular Aa inj_D.
have [L [D_L L_D]] := finite_injective_linear_inverse_exists basis inj_D.
pose C := onorm L+1.
have C0 : 0 < C.
  have nonnegative : 0 <= onorm L := hom_operator_norm_nonnegative IP IP basis L.
  rewrite /C; lra.
have lower v : N v <= C*N (D a v).
  have size := @hom_operator_norm_bound R E E _ _ IP IP m _ basis L (D a v).
  rewrite D_L in size.
  apply: le_trans size (ler_wpM2r (inner_norm_nonnegative IP _) _).
  by rewrite /C lerDl.
pose e := 1/(2*C).
have e0 : 0 < e by rewrite /e divr_gt0 ?mulr_gt0 ?ltr0n.
have [d [d0 continuity]] := norm_class_one_continuity regular Aa e0.
have [b [b0 inside]] := (norm_class_one_zero regular Aa).1.
pose t := Num.min b d.
have t0 : 0 < t by rewrite /t lt_min b0 d0.
pose U := [set x : E | N (x-a)<t].
have Ua : U a by rewrite /U /mkset subrr inner_norm0.
have sub_U : U `<=` A.
  move=> x Ux; have close : N (x-a)<b by apply: lt_le_trans Ux _; rewrite /t ge_min lexx.
  have h := inside (x-a) close.
  by rewrite addrC subrK in h.
have open_U x : U x -> norm_domain_interior N U x.
  exact: (@norm_open_ball_domain_interior R E N hN a t x).
have regular_U := @norm_class_one_field_open_restriction R E E N N A U F D sub_U open_U regular.
have smooth_U := @norm_class_open_restriction R E E N N hN hN A U F k sub_U open_U smooth.
have CE : C*e = 1/2.
  have Cne : C != 0 by rewrite gt_eqF.
  rewrite /e; field; by rewrite ?Cne.
have all_inj x (Ux : U x) : injective (D x).
  move=> v w equal; apply/eqP; rewrite -subr_eq0 -(inner_norm_eq0 IP); apply/eqP.
  have zero : D x (v-w) = 0 by rewrite (linB (hom_linear (D x))) equal subrr.
  have x_close : N (x-a)<d by apply: lt_le_trans Ux _; rewrite /t ge_min lexx orbT.
  have x_in : A (a+(x-a)) by rewrite addrC subrK; exact: sub_U x Ux.
  have difference := continuity (x-a) x_in x_close (v-w).
  have centre : a+(x-a) = x by rewrite addrC subrK.
  rewrite centre (linB (hom_eval_linear _)) zero sub0r inner_normN in difference.
  have small := le_trans (lower (v-w)) (ler_wpM2l (ltW C0) difference).
  rewrite mulrA CE in small.
  have n0 := inner_norm_nonnegative IP (v-w).
  lra.
have [Lx inverse] := @norm_finite_inverse_field_exists R E N hN m _ basis U D all_inj.
have [r [r0 [ball_in [G diffeo]]]] := @norm_local_diffeomorphism_from_inverse_field R E N hN
  (@euclidean_own_norm_complete R m) U F D Lx a k smooth_U regular_U Ua
  (fun x hx => (inverse x hx).1) (fun x hx => (inverse x hx).2.1) (fun x hx => (inverse x hx).2.2).
exists r, G; split=> //; split; last exact diffeo.
by move=> x hx; exact: sub_U x (ball_in x hx).
Qed.

End ComparisonLocalProjectionInverse.
