(** MK2, Corollary 3.17. Once the velocity has a
    continuous representative, so does the right hand
    side of the weak momentum equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerProductUP HilbertFormCompactness RealNormUP
  EuclideanCoordinateTopology EuclideanHomOperator FiniteCoordinates NormRegularity
  NormRegularityOperations NormRegularityFiniteSum NormRegularityBilinear NormBoundedBilinearUP.
From MK2 Require Import ReachOperatorActions ReachGraphMomentum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphRhsClass.
Variables (R : realType) (m q : nat).
Variable X : lmodType R.
Variable NX : X -> R.
Hypothesis GX : is_real_norm NX.
Local Notation V := (R_n R m).
Local Notation B := (Hom V V).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation NV := (inner_norm hV).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GB := (@euclidean_operator_norm_is_norm R m m).
Local Notation IP := (@euclidean_inner_product R m).
Local Notation e := (@coordinate_basis R m).
Local Notation S := (fun z:R^o=>`|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation momentum_rhs := (@mk2_graph_momentum_rhs R m).

Lemma mk2_inner_product_class (A : set X) (v w : X -> V) k :
  norm_class GX GV A v k -> norm_class GX GV A w k ->
  norm_class GX GS A (fun x=>IP (v x) (w x)) k.
Proof.
move=> hv hw.
have hB : norm_bounded_bilinear NV NV S IP.
  split; first exact: inner_bilinear hV.
  exists 1; split; first exact: ler01.
  by move=> u z; rewrite mul1r; exact: inner_cauchy.
exact: (@norm_class_bilinear R X V V R^o NX NV NV S GX GV GV GS A v w IP k hB hv hw).
Qed.

Lemma mk2_graph_momentum_rhs_class (A : set X) (Dg : X -> Hom V B) (v : X->V) k :
  (forall i, norm_class GX GB A (fun x=>Dg x (e i)) k) ->
  norm_class GX GV A v k ->
  norm_class GX GV A (fun x=>momentum_rhs (Dg x) (v x)) k.
Proof.
move=> hG hv.
have hInterior x (hx : A x) := (@norm_class_continuous R X V NX NV GX GV A v k hv x hx).1.
pose r (i : 'I_m) x := IP (v x) (Dg x (e i) (v x))/2.
have hRI i : norm_class GX GS A (r i) k.
  have h := mk2_inner_product_class hv (mk2_operator_action_class (hG i) hv).
  have hHalf := @norm_class_scale R X R^o NX S GX GS A
    (fun x=>IP (v x) (Dg x (e i) (v x))) (2:R)^-1 k h.
  apply: (norm_class_domain_agreement _ hHalf)=> x _.
  by change ((2:R)^-1*IP (v x) (Dg x (e i) (v x))=r i x); rewrite /r mulrC.
have hSum : norm_class GX GV A (fun x=>\sum_(i:'I_m) r i x*:e i) k.
  apply: (@norm_class_finite_sum R X V NX NV GX GV A [the finType of 'I_m]
    (fun i x=>r i x*:e i) k).
  - exact hInterior.
  - move=> i; exact: (norm_class_scalar_product (hRI i)
      (@norm_class_constant R X V NX NV GX GV A (e i) k hInterior)).
apply: (norm_class_domain_agreement _ hSum)=> x _.
have hEq i : (momentum_rhs (Dg x) (v x)) i=r i x by rewrite /momentum_rhs /mk2_graph_momentum_rhs ffunE.
rewrite -[RHS](euclidean_coordinate_expansion (momentum_rhs (Dg x) (v x))).
by apply: eq_bigr=> i _; rewrite hEq.
Qed.
End ReachGraphRhsClass.
