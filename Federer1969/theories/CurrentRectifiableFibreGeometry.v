(** Federer (1969), 4.1.30, p. 388:
    sum the original full fibre on its
    common actual tangent exterior line. Positive
    degree gives simplicity, and a nonzero
    total has the printed tangent and
    signed length formula in every degree. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import NormDifferentialUP NormMetric
  ModuleQuotient SubspaceCarrier RealNormUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorNorm AssociatedSubspace SimpleElementary
  CurrentCoefficientNorms SmoothCompactSet LipschitzUP PartialFunctionUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureApproximateTangentUP HausdorffMeasure CurrentAreaFibreSumUP
  CurrentAreaFibreCommonLine CurrentSimpleVectorEuclideanNorm
  CurrentRectifiableFieldUP CurrentRectifiableNormalisedImageSealed
  CurrentRectifiableFibreCommonLine.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_fibre_geometry]: simplicity,
    actual image tangent and every-point signed
    formula in 4.1.30, p. 388.
    The literal zero-degree simplicity issue remains
    separate. Actual tangent and signed identities
    retain degree zero and every original
    source point, including defined zero terms. *)
Theorem current_rectifiable_fibre_geometry
    (R:realType) (h2:(1+1:R)!=0) n nu m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (G:R_n R n->R_n R nu):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu))) U G->
  let W:=current_rectifiable_field_locus xi in
  let Z:=G @` W in
  let H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m in
  let u:=@CurrentRectifiableNormalisedImage.value R n nu m W G xi in
  measure_almost_everywhere_on H Z [set y|
    forall eta:exterior_power (R_n R nu) m,
      @is_current_area_fibre_sum R (R_n R n) nu m G u y eta->
      ((0<m)%N->simple eta) /\
      (eta!=0->
        measure_approximate_tangent_cone
          (inner_norm_real_norm (@euclidean_inner_productP R nu))
          (measure_restrict H Z) m y=[set v|FedererSimple.T eta v] /\
        forall x v,G x=y->partial_function_graph u x v->
          exists s:R,(s = 1 \/ s= -1) /\
            v=(s*exterior_norm h2 (@euclidean_inner_productP R n) (xi x))*:
              ((exterior_norm h2 (@euclidean_inner_productP R nu) eta)^-1*:eta))].
Proof.
move=>hXi hLocal W Z H u.
pose hH:=@hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R nu)) m.
have hLine:=(measure_almost_everywhere_on_implication _ _ _).1
  (@current_rectifiable_fibre_common_line R h2 n nu m U hU K xi G hXi hLocal).
apply:(measure_almost_everywhere_on_implication _ _ _).2.
apply:(measure_almost_everywhere_mono hH _ hLine)=>y hAt hZY eta hSum.
have[tau [hSimple [hTau [hPlane [hTerms hMass]]]]]:=hAt hZY.
have hEtaSimple:(0<m)%N->simple eta.
  move=>hPositive.
  exact:(@current_area_fibre_sum_positive_simple R h2 (R_n R n) nu m
    G u y eta tau hTau hSum hTerms hPositive hSimple).
split;first exact:hEtaSimple.
move=>hEta.
have[c hEtaValue]:=@current_area_fibre_sum_common_line R h2 (R_n R n)
  nu m G u y eta tau hTau hSum hTerms.
have hC:c!=0.
  apply/eqP=>hZero;by move:hEta;rewrite hEtaValue hZero scale0r eqxx.
split.
- rewrite hPlane hEtaValue.
  apply/seteqP;split=>z.
  + exact:(@associated_scale_nonzero R (R_n R nu) m tau c hC z).2.
  + exact:(@associated_scale_nonzero R (R_n R nu) m tau c hC z).1.
- move=>x v hXY hValue.
  have[s [hSign hSigned]]:=@current_area_fibre_sum_signed_terms R h2 (R_n R n)
    nu m G u y eta tau hTau hSum hTerms hEta x v hXY hValue.
  have hEtaNorm:=@current_simple_vector_euclidean_norm R h2 nu m eta hEtaSimple.
  exists s;split;first exact:hSign.
  by rewrite (hMass x v hXY hValue) hEtaNorm in hSigned.
Qed.
