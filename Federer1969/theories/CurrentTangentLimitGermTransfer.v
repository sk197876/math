(** Federer (1969), 4.3.18, p. 458, and 4.3.19, p. 460.
    Replacing a current by a germ representative at the
    centre preserves its full local flat tangent limit. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentSupportGeometry CurrentTangentRescaling CurrentTangentGermLimit CurrentTangentLocalFlat.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentLimitGermTransfer.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation scale b r hr P := (@current_tangent_rescale R h2 n m b r hr P).
Local Notation Lim b P Q := (@is_current_local_flat_limit_at_infinity R h2 n m
  (fun r hr => scale b r hr P) Q).

(** Source for [current_tangent_limit_germ_transfer]: the
    local reduction used in Federer 4.3.18, p. 458, and the
    ball-cut reduction in 4.3.19, p. 460. *)
Lemma current_tangent_limit_germ_transfer b (T P Q : C) :
  ~ spt (T-P) b -> Lim b P Q -> Lim b T Q.
Proof.
move=> hOff hLim.
apply: (@current_local_flat_limit_eventual_germ R h2 n m
  (fun r hr => scale b r hr T) (fun r hr => scale b r hr P) Q _ hLim).
move=> W _ hW.
have [l [hl hL]] := @current_tangent_rescale_eventually_avoids R h2 n m (T-P) b W hOff hW.
exists l; split=> // r hr hR.
rewrite -current_tangent_rescale_sub.
exact: (hL r hr hR).
Qed.
End CurrentTangentLimitGermTransfer.
