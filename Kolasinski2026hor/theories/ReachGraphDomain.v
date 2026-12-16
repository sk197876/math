(** MK2, Corollary 3.17. The closed graph domain includes
    the radius infinity. The margin about the nearest point
    locates the compact comparison ball and its interior. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormRegularityOperations NormRegularityLocal
  NormDifferentialUP NormBoundedLinearTopology NormOpenDomainLaws NormLinearDomainLaws RelativeClassUP.
From MK2 Require Import PositiveCosineZero.
From MK2 Require Import ReachBallGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphDomain.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GW := (inner_norm_real_norm hW).
Local Notation pi := (@mk2_pi R).

Definition mk2_graph_closed_base (c : V) (r : \bar R) : set V :=
  [set x | ((NV (x-c))%:E <= r)%E].

Definition mk2_graph_open_base (c : V) (r : \bar R) : set V :=
  [set x | ((NV (x-c))%:E < r)%E].

Lemma mk2_graph_open_base_interior (c : V) (r : \bar R) x :
  mk2_graph_open_base c r x -> norm_domain_interior NV (mk2_graph_open_base c r) x.
Proof.
case: r=> [d| |].
- move=> hx; change (is_true ((NV (x-c))%:E < d%:E)%E) in hx; rewrite lte_fin in hx.
  have he := @norm_open_ball_domain_interior R V NV GV c d x hx.
  have hEq : mk2_graph_open_base c d%:E = [set z | NV (z-c)<d].
    apply/seteqP; split=> z.
    + move=> hz; have hez : ((NV (z-c))%:E < d%:E)%E := hz.
      by move: hez; rewrite lte_fin.
    + move=> hz; change (is_true ((NV (z-c))%:E < d%:E)%E).
      by rewrite lte_fin.
  by rewrite hEq.
- move=> _.
  have hEq : mk2_graph_open_base c +oo%E = setT.
    by apply/seteqP; split=> z // _; exact: ltry.
  by rewrite hEq; exact: norm_full_domain_interior.
- by move=> hx; have : ((NV (x-c))%:E < -oo)%E := hx; rewrite ltNge leNye.
Qed.

Lemma mk2_graph_base_interior_class (c : V) (r : \bar R) (f : V -> W) k :
  @norm_class_relative R V W NV NW GV GW (mk2_graph_closed_base c r) (mk2_graph_closed_base c r) f k ->
  norm_class GV GW (mk2_graph_open_base c r) f k.
Proof.
move=> hRel.
pose B := mk2_graph_open_base c r.
pose A := mk2_graph_closed_base c r.
have hBA : B `<=` A by move=> z hz; exact: ltW hz.
apply: norm_class_local_representatives=> x hx.
have [U [g [hxU [hClass hMatch]]]] := hRel x (hBA x hx).
pose O := B `&` U.
have hO z (hz : O z) : norm_domain_interior NV O z.
  apply: norm_domain_intersection_interior.
  - exact: mk2_graph_open_base_interior hz.1.
  - exact: (@norm_class_continuous R V W NV NW GV GW U g k hClass z hz.2).1.
exists O,g; split; first exact (conj hx hxU).
split; first by move=> z hz; exact hz.1.
split.
- exact: (@norm_class_open_restriction R V W NV NW GV GW U O g k
    (fun z hz=>hz.2) hO hClass).
- move=> z hz; exact: esym (hMatch z (hBA z hz.1) hz.2).2.
Qed.

Lemma mk2_graph_nearest_margin (c a : V) (r : \bar R) (rho : R) x :
  (((NV (a-c)+pi*rho)%R)%:E <= r)%E ->
  (NV (x-a) <= pi*rho -> mk2_graph_closed_base c r x) /\
  (NV (x-a) < pi*rho -> mk2_graph_open_base c r x).
Proof.
move=> hMargin.
have hStep : x-c=(x-a)+(a-c) by rewrite addrA subrK.
have hTriangle : NV (x-c) <= NV (a-c)+NV (x-a).
  rewrite hStep addrC; exact: inner_norm_triangle.
split.
- move=> hx; apply: le_trans _ hMargin; rewrite lee_fin.
  apply: le_trans hTriangle _.
  by rewrite lerD2l.
- move=> hx; apply: lt_le_trans _ hMargin; rewrite lte_fin.
  apply: le_lt_trans hTriangle _.
  by rewrite ltrD2l.
Qed.
End ReachGraphDomain.
