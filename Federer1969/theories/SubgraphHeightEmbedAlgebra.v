(** Federer (1969), 4.5.9(12)–(13), p. 489. The actual height
    pushforward commutes with the boundary and the slice sign. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormRegularity
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentPushforwardBoundary
  CurrentPushforwardLinear CurrentPushforwardCongruence
  CurrentPushforwardSealed NormalTopSlabForm NormalTopCoefficient
  SubgraphHeightSliceGeometry SubgraphHeightEmbedPushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightEmbedAlgebra.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Variable s : R.
Local Notation N := (n + 1)%N.
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation q := (@subgraph_height_embed R n s).
Local Notation qImage := (@subgraph_height_embed_image R n s).
Local Notation qSmooth := (@subgraph_height_embed_smooth R n s).
Local Notation C := (@current_space R h2 n setT hV m).
Local Notation push k T :=
  (@subgraph_height_embed_pushforward R h2 n k s T).
Local Notation proper k T := (@subgraph_height_embed_proper R h2 n k s T).

(** Source for [subgraph_height_embed_boundary]: the actual boundary
    of the image Delta_s#Q is Delta_s#(boundary Q) by the boundary
    law of 4.1.7, p. 359, used in Federer 4.5.9(13), p. 489. *)
Theorem subgraph_height_embed_boundary
    (Q : @current_space R h2 n setT hV m.+1) :
  @current_boundary R h2 N m setT hU (push m.+1 Q) =
  push m (@current_boundary R h2 n m setT hV Q).
Proof.
pose B := @current_boundary R h2 n m setT hV Q.
pose hB := @current_pushforward_boundary_proper R h2 n N m setT setT hV Q
  q qImage (proper m.+1 Q).
apply: (eq_trans (@current_pushforward_boundary R h2 n N m
  setT setT hV hU Q q qImage qSmooth (proper m.+1 Q))).
exact: (@current_pushforward_current_congruence R h2 n N m setT setT hV hU
  q qImage qSmooth B B hB (proper m B) (erefl B)).
Qed.

(** Source for [subgraph_height_embed_linear]: the Delta_s image
    in Federer 4.5.9(13), p. 489, is linear in the original current,
    by the support-proper linearity of 4.1.7, p. 359. *)
Local Lemma subgraph_height_embed_linear c (Q P : C) :
  push m (c *: Q + P) = c *: push m Q + push m P.
Proof.
exact: (@current_pushforward_linear R h2 n N m setT setT hV hU
  q qImage qSmooth c Q P (proper m Q) (proper m P) (proper m (c *: Q + P))).
Qed.

(** Source for [subgraph_height_embed_zero]: the zero base current
    has zero Delta_s image, supporting the sign in Federer 4.5.9(13),
    p. 489, by the original pushforward linearity. *)
Local Lemma subgraph_height_embed_zero : push m 0 = 0.
Proof.
have h := subgraph_height_embed_linear 1 0 0.
rewrite !scale1r addr0 in h.
by apply: (addrI (push m 0)); rewrite addr0 -h.
Qed.

(** Source for [subgraph_height_embed_opp]: the actual Delta_s
    pushforward preserves the slice sign in Federer 4.5.9(13),
    p. 489, by the original support-proper linearity. *)
Theorem subgraph_height_embed_opp (Q : C) : push m (- Q) = - push m Q.
Proof.
have h := subgraph_height_embed_linear (-1) Q 0.
by rewrite !scaleN1r !addr0 subgraph_height_embed_zero addr0 in h.
Qed.
End SubgraphHeightEmbedAlgebra.
