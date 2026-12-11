(** Federer (1969), 4.1.30, p. 388:
    the geometric conclusions hold almost everywhere
    in the whole target space. On
    the actual image use the preceding
    full-fibre tangent argument; outside it the
    actual density is defined and zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient FiniteExteriorPowers NormDifferentialUP
  RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  ExteriorPowers ExteriorNorm AssociatedSubspace SimpleElementary
  SmoothCompactSet LipschitzUP PartialFunctionUP MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction MeasureApproximateTangentUP
  HausdorffMeasure CurrentRectifiableFieldUP CurrentRectifiableImageDensity
  CurrentRectifiableImageOutside CurrentRectifiableNormalisedImageSealed
  CurrentRectifiableFibreGeometry CurrentRectifiableImageDensityDomain
  CurrentAreaFibreSumUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_image_geometry]: the
    literal target-wide almost-everywhere scope of the
    simplicity, actual tangent and signed summand
    conclusions in 4.1.30, p. 388.
    Positive degree is needed only for
    literal simplicity. Tangent and signed assertions
    retain every degree and original fibre point. *)
Theorem current_rectifiable_image_geometry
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
  let eta:=@current_rectifiable_image_density R h2 n nu m W G xi in
  measure_almost_everywhere H [set y|
    forall v,partial_function_graph eta y v->
      ((0<m)%N->simple v) /\
      (v!=0->
        measure_approximate_tangent_cone
          (inner_norm_real_norm (@euclidean_inner_productP R nu))
          (measure_restrict H Z) m y=[set z|FedererSimple.T v z] /\
        forall x w,G x=y->partial_function_graph u x w->
          exists s:R,(s = 1 \/ s= -1) /\
            w=(s*exterior_norm h2 (@euclidean_inner_productP R n) (xi x))*:
              ((exterior_norm h2 (@euclidean_inner_productP R nu) v)^-1*:v))].
Proof.
move=>hXi hLocal W Z H u eta.
pose hH:=@hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R nu)) m.
have hGeometry:=(measure_almost_everywhere_on_implication _ _ _).1
  (@current_rectifiable_fibre_geometry R h2 n nu m U hU K xi G hXi hLocal).
apply:(measure_almost_everywhere_mono hH _ hGeometry)=>y hAt v hV.
case:(pselect (Z y))=>hZY.
- apply:hAt;first exact:hZY.
  exact:(@current_rectifiable_image_density_graph R h2 n nu m W G xi y v).1 hV.
- have hZero:=@current_rectifiable_image_density_outside
    R h2 n nu m W G xi y hZY.
  have hVZero:v=0:=partial_function_single_valued hV hZero.
  rewrite hVZero;split;last by rewrite eqxx.
  move=>hPositive.
  have hSimple:=@simple_scale R (R_n R nu) m
    (e_lambda (fun _:'I_m=>(0:R_n R nu)) (ord_tuple m)) 0%R hPositive
    (product_simple _).
  by rewrite scale0r in hSimple.
Qed.

(** Source for [current_rectifiable_full_fibre_values]: Federer 4.1.30,
    p. 388. For almost every target point the image density exists.
    When it is nonzero, every point in the fibre of g = G restricted
    to W has a defined normalised image vector with the printed sign
    and length. The domain assertion follows from the full-fibre sum
    of 4.1.25, p. 383. *)
Theorem current_rectifiable_full_fibre_values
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
  let eta:=@current_rectifiable_image_density R h2 n nu m W G xi in
  measure_almost_everywhere H [set y | exists v,
    partial_function_graph eta y v /\
    ((0 < m)%N -> simple v) /\
    (v != 0 ->
      measure_approximate_tangent_cone
        (inner_norm_real_norm (@euclidean_inner_productP R nu))
        (measure_restrict H Z) m y = [set z | FedererSimple.T v z] /\
      forall x, W x -> G x = y ->
        exists w, partial_function_graph u x w /\ exists s : R,
          (s = 1 \/ s = -1) /\
          w = (s * exterior_norm h2 (@euclidean_inner_productP R n) (xi x)) *:
            ((exterior_norm h2 (@euclidean_inner_productP R nu) v)^-1 *: v))].
Proof.
move=> hXi hLocal W Z H u eta.
have hH := @hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m.
have hDom := @current_rectifiable_image_density_conull_domain R h2 n nu m U hU K xi G hXi hLocal.
have hGeo := @current_rectifiable_image_geometry R h2 n nu m U hU K xi G hXi hLocal.
apply: (measure_almost_everywhere_mono hH _ (measure_almost_everywhere_and hH hDom hGeo))
  => y [[v hv] hy].
have [hs ht] := @hy v hv.
exists v; split; first exact hv.
split; first exact hs.
move=> hn; have [hPlane hAll] := ht hn.
split; first exact hPlane.
have hSum := (@current_rectifiable_image_density_graph R h2 n nu m W G xi y v).1 hv.
move=> x _ hxy.
have [w hw] := @current_area_fibre_sum_input_domain R (R_n R n) nu m G u y v hSum x hxy.
exists w; split; first exact hw.
exact: (@hAll x w hxy hw).
Qed.
