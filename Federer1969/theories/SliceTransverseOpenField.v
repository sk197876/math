(** Federer (1969), 4.3.11, p. 449: the weighted fibre
    coefficient on the original open domain. Both the
    variation and pointwise orientation use the original
    normalized representation of 4.1.7, pp. 355–358. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanLinearMaps EuclideanFullDomainMeasure ExteriorGrading ExteriorNorm
  AlternatingDual CurrentVectorContraction MapSliceBallForm
  CurrentSpaces CurrentDomain CurrentSupportGeometry CurrentIntegrationCriterion
  CurrentOrientationSealed CurrentOpenAmbientVariationSealed
  CurrentOpenRestriction CurrentRectifiableSourceUP CurrentRectifiableSourceOpenRestriction
  MetricDensities PartialFunctionUP MeasureUP SliceTransverseFibreField.
From Federer Require Export SliceTransverseOpenCoefficient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OpenField.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation m := (n+k)%N.
Local Notation E a := (R_n R a).
Local Notation X := (E N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X=>True).
Local Notation hFull := (fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Variable U : set XT.
Hypothesis hU : forall x,U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R N U).
Local Notation CU q := (@current_space R h2 N U hU q).
Local Notation CF q := (@current_space R h2 N Full hFull q).
Local Notation SU q := (@current_support R h2 N U hU q).
Local Notation SF q := (@current_support R h2 N Full hFull q).
Local Notation RS q := (@current_open_restriction R h2 N q U Full hU hFull (fun _ _=>Logic.I)).
Local Notation G V hV T hT := (@CurrentOpenAmbientVariation.value R h2 N m V hV T hT).
Local Notation Ori V hV T hT := (@CurrentOrientation.value R h2 N m V hV T hT).
Local Notation pt x := (@euclidean_full_domain_point R N x).
Variables (T : CU m) (hT : @is_integration_representable_current R h2 N m U hU T).
Variables (f : X->E n) (D : X->Hom X (E n)) (z : E n) (alpha : X->R).
Local Notation rho := (@slice_transverse_open_multiplicity R h2 N n k U hU T hT).
Local Notation eta := (@slice_transverse_open_orientation R h2 N n k U hU T hT).
Local Notation FieldO := (@slice_transverse_open_fibre_field R h2 N n k U hU T hT f D z alpha).

Variables (Q : CF m) (hQ : @is_integration_representable_current R h2 N m Full hFull Q).
Variables (F : X->E n) (DF : X->Hom X (E n)) (beta : X->R).
Hypotheses (eS : SF m Q=SU m T) (eG : G Full hFull Q hQ=G U hU T hT)
  (eO : forall b:UT,forall v, partial_function_graph (Ori Full hFull Q hQ) (pt (set_val b)) v <->
    partial_function_graph (Ori U hU T hT) b v)
  (eLocal : forall x,SU m T x -> F x=f x /\ DF x=D x /\ beta x=alpha x).
Local Notation rhoF := (@slice_transverse_fibre_multiplicity R h2 N n k Q hQ).
Local Notation etaF := (@slice_transverse_fibre_orientation R h2 N n k Q hQ).
Local Notation FieldF := (@slice_transverse_fibre_field R h2 N n k F DF z Q hQ beta).

(** Source for [slice_transverse_field_open_agreement]:
    the coefficient in the two presentations of the
    original fibre in Federer 4.3.11, p. 449. *)
Lemma slice_transverse_field_open_agreement x : U x ->
  FieldF x=FieldO x.
Proof.
move=> hxU.
have er : rhoF x=rho x.
  by rewrite /slice_transverse_fibre_multiplicity /slice_transverse_open_multiplicity eG.
have ev : etaF x=eta x.
  rewrite /slice_transverse_fibre_orientation /slice_transverse_open_orientation.
  congr (xget 0 _); apply/seteqP; split=> v.
  - move=> hv.
    pose b : UT := exist _ x (mem_set hxU).
    exists b; split; first reflexivity.
    exact: (@eO b v).1 hv.
  move=> [b [hb hv]]; rewrite -hb.
  exact: (@eO b v).2 hv.
rewrite /slice_transverse_fibre_field /slice_transverse_open_fibre_field eS /=.
case: (pselect (SU m T x))=> hxT.
- have [eF [eD eB]] := @eLocal x hxT.
  rewrite eF; case: (pselect (f x=z /\ SU m T x))=> hx; last by [].
  by rewrite /slice_transverse_fibre_vector er ev eD eB.
case: (pselect (F x=z /\ SU m T x))=> hFibreF; first exact: False_rect _ (hxT hFibreF.2).
by case: (pselect (f x=z /\ SU m T x))=> hFibreU; [exact: False_rect _ (hxT hFibreU.2)|].
Qed.

(** Source for [slice_transverse_open_fibre_source]:
    the original Hausdorff action of 4.3.11, p. 449,
    restricted to the specified open domain. *)
Theorem slice_transverse_open_fibre_source (S0 : CF k) :
  @is_current_rectifiable_source R h2 N k Full hFull FieldF S0 ->
  @is_current_rectifiable_source R h2 N k U hU FieldO (RS k S0).
Proof.
move=> hS.
exact: (@current_rectifiable_source_open_restriction_agreement R h2 N k Full U hFull hU
  (fun _ _=>Logic.I) FieldF FieldO S0 hS slice_transverse_field_open_agreement).
Qed.
End OpenField.
