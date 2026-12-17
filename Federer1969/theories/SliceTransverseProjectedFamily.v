(** Federer (1969), 4.3.11, pp. 448–449:
    sum the projected variation estimates of the finitely
    many boundary strata. The same compactly localized
    variation is used in 4.3.10, p. 447. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanSubmanifoldUP TangentConeUP EuclideanLebesgueDimensions MeasureUP MeasureBasic
  RegularMeasureUP MeasureFiniteUnionBound MetricDensities SliceTransverseProjectedVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ProjectedFamily.
Variable R : realType.
Variables N n k : nat.
Local Notation m := (n+k)%N.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variables (U : set (XT N)) (f : E N->E n) (D : E N->Hom (E N) (E n)).
Variable mu : set (IT N)->\bar R.
Hypotheses (hf : is_norm_class_one_field (NX N) (NX n) U f D)
  (hm : is_measure mu) (hr : is_regular_measure mu).
Variable I : finType.
Variables (L S : I->set (XT N)) (B : set (XT N)).
Hypotheses (hL : forall i,@is_euclidean_submanifold R N m 1%N (L i))
  (hS : forall i,compact (S i)) (hSU : forall i,S i `<=` U)
  (hSL : forall i,S i `<=` L i) (hCover : B `<=` \bigcup_i S i)
  (hRank : forall i x,S i x -> forall y : E n,
    exists v, norm_tangent_cone (NX N) (L i) x v /\ D x v=y).
Variable b : R.
Hypotheses (hb : 0<b)
  (hDensity : forall i x,S i x -> (@upper_metric_density R (IT N) m mu x<b%:E)%E).

(** Source for [slice_transverse_projected_family]: the
    finite covering of the boundary variation in the
    transverse assertion of Federer 4.3.11, p. 448. *)
Theorem slice_transverse_projected_family :
  exists a : R, 0<=a /\
    forall A : set (IT n), measure_measurable Leb A -> (Leb A< +oo)%E ->
      (mu ((f @^-1` A) `&` B)<=a%:E*Leb A)%E.
Proof.
have hEach i := @slice_transverse_projected_variation R N n k U (L i) (S i) f D mu (@hL i) hf
  (@hS i) (@hSU i) (@hSL i) (@hRank i) hm hr b hb (@hDensity i).
have [c hC] := choice hEach.
pose a := \sum_(i : I) c i.
exists a; split; first by apply: sumr_ge0=> i _; exact: (hC i).1.
move=> A hA hAf.
pose G i := (f @^-1` A) `&` S i.
have hSub : (f @^-1` A) `&` B `<=` \bigcup_i G i.
  move=> x [hxA hxB]; have [i _ hi] := @hCover x hxB.
  by exists i; [exact: Logic.I|split].
apply: le_trans (@measure_mono R (IT N) mu hm _ _ hSub) _.
apply: le_trans (@measure_finite_union_bound R (IT N) I mu G hm) _.
have hFin : Leb A \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative hLeb A)).
rewrite -(fineK hFin) -EFinM /a big_distrl -sumEFin.
apply: lee_sum=> i _.
rewrite EFinM (fineK hFin).
exact: (hC i).2 A hA hAf.
Qed.
End ProjectedFamily.
