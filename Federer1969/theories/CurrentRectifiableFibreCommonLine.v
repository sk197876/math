(** Federer (1969), 4.1.30, p. 388:
    all original normalized terms over almost
    every target point lie on one
    actual tangent exterior line. Reuse the
    original coarea image alternative, measurable target
    orientation and exact chart-associated-plane law. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import PartialMetricLipschitz EuclideanLinearMaps NormDifferentialUP NormMetric
  ModuleQuotient SubspaceCarrier RealNormUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorNorm AssociatedSubspace SimpleProportionality
  CurrentCoefficientNorms SmoothCompactSet LipschitzUP PartialFunctionUP
  PartialFunctionBasic MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction MeasureApproximateTangentUP
  MeasureApproximateDifferentialUniqueness PartialExteriorNormLaws
  HausdorffMeasure RectifiableOrientation RectifiableCoareaImageUP
  CurrentRectifiableFieldUP CurrentRectifiableImageCarrier
  CurrentRectifiableGoodSourceFibres CurrentRectifiableGoodChartFibres
  CurrentRectifiableNormalisedImageUP CurrentRectifiableNormalisedImageSealed
  CurrentRectifiableNormalisedAssociated CurrentRectifiableNormalisedImageMass
  CurrentSimpleVectorEuclideanNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_fibre_common_line]: the
    common image direction and exact term
    length used in the last displayed
    formula of 4.1.30, p. 388.
    Every source point of the original
    full fibre remains quantified. Values outside
    W are defined and zero. *)
Theorem current_rectifiable_fibre_common_line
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
    exists tau:exterior_power (R_n R nu) m,
      simple tau /\ tau!=0 /\
      measure_approximate_tangent_cone
        (inner_norm_real_norm (@euclidean_inner_productP R nu))
        (measure_restrict H Z) m y=[set v|FedererSimple.T tau v] /\
      (forall x v,G x=y->partial_function_graph u x v->
        exists c:R,v=c*:tau) /\
      forall x v,G x=y->partial_function_graph u x v->
        @current_vector_mass R h2 nu m v=
          exterior_norm h2 (@euclidean_inner_productP R n) (xi x)].
Proof.
move=>hXi hLocal W Z H u.
pose hH:=@hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R nu)) m.
have[hZ hRectZ]:=@current_rectifiable_image_carrier R h2 n nu m U hU K xi G hXi hLocal.
have[orientation [hOrientation _]]:=@federer_3_2_25 R m nu Z hRectZ.
have hOrientationAt:=(measure_almost_everywhere_on_implication _ _ _).1
  (rectifiable_orientation_tangent hOrientation).
have hSource:=@current_rectifiable_good_source_full_fibres
  R h2 n nu m U hU K xi G hXi hLocal.
have hCharts:=@current_rectifiable_good_chart_full_fibres
  R h2 n nu m U hU K xi G hXi hLocal.
have hAll:=measure_almost_everywhere_and hH hOrientationAt
  (measure_almost_everywhere_and hH hSource hCharts).
apply:(measure_almost_everywhere_on_implication _ _ _).2.
apply:(measure_almost_everywhere_mono hH _ hAll)=>y [hAt [hGood hChartAt]] hZY.
have[tau [hTauValue [hPlane _]]]:=hAt hZY.
have[hSimpleTau hUnit]:=rectifiable_orientation_unit_simple hOrientation hTauValue.
have hTau:tau!=0.
  by rewrite -(exterior_norm_eq0 (euclidean_two_nonzero R)
    (@euclidean_inner_productP R nu)) hUnit oner_eq0.
have hOutsideValue x v:(~W x)->partial_function_graph u x v->v=0.
  move=>hOutside hV.
  have hZero:partial_function_graph u x 0.
    apply:(@CurrentRectifiableNormalisedImage.laws R n nu m W G xi x 0).2.
    left;by split.
  exact:partial_function_single_valued hV hZero.
have hMass x v:G x=y->partial_function_graph u x v->
    @current_vector_mass R h2 nu m v=
      exterior_norm h2 (@euclidean_inner_productP R n) (xi x).
  move=>hXY hV.
  case:(pselect (W x))=>hWX.
  - have[C [psi [_ hChart]]]:=hChartAt x hWX hXY.
    have[hSimple [hAssociated _]]:=hGood x hWX hXY.
    rewrite (@current_rectifiable_normalised_chart_mass R h2 m n nu W C psi G xi
      x v hWX hChart hSimple hAssociated hV).
    exact:(@current_simple_vector_euclidean_norm R h2 n m (xi x) (fun _=>hSimple)).
  - have hZero:=hOutsideValue x v hWX hV.
    have hXiZero:xi x=0.
      case:(eqVneq (xi x) 0)=>[hZeroXi|hNonzero];first exact:hZeroXi.
      exfalso;exact:hWX hNonzero.
    by rewrite hZero hXiZero
      (real_seminorm_zero (@current_vector_mass_real_norm R h2 nu m).1)
      exterior_norm_zero.
have hTerms x v:G x=y->partial_function_graph u x v->exists c:R,v=c*:tau.
  move=>hXY hV.
  case:(eqVneq v 0)=>[hZero|hNonzero].
  - exists 0;by rewrite scale0r.
  - have hWX:W x.
      apply:contrapT=>hOutside.
      by move:hNonzero;rewrite (hOutsideValue x v hOutside hV) eqxx.
    have[C [psi [_ hChart]]]:=hChartAt x hWX hXY.
    have[hSimple [hAssociated hImagePoint]]:=hGood x hWX hXY.
    have[d [hApprox hAssociatedImage]]:=
      @current_rectifiable_normalised_chart_associated R h2 m n nu W C psi G xi
        x v hWX hChart hSimple hAssociated hV hNonzero.
    have[d0 [j [hApprox0 [hNorm hAlternative]]]]:=hImagePoint.
    have hSame:d0=d:=measure_approximate_differential_unique hApprox0 hApprox.
    subst d0.
    have[hOutside|[e [hLinear [j0 [z [_ [hApproxE [hNormE [hJ0 _]]]]]]]]]:=
      (@CurrentRectifiableNormalisedImage.laws R n nu m W G xi x v).1 hV.
    + exfalso;exact:hOutside.1 hWX.
    + have hSameE:e=d:=measure_approximate_differential_unique hApproxE hApprox.
      subst e.
      have hSameJ:j0=j:=partial_exterior_norm_unique hNormE hNorm.
      rewrite hSameJ in hJ0.
      have hRange:partial_function_range d=
          measure_approximate_tangent_cone
            (inner_norm_real_norm (@euclidean_inner_productP R nu))
            (measure_restrict H Z) m y.
        case:hAlternative=>[hZeroJ|[hRange _]];last by rewrite -hXY.
        by move:hJ0;rewrite hZeroJ eqxx.
      have hEqual:forall z,FedererSimple.T v z<->FedererSimple.T tau z.
        have hSets:[set z|FedererSimple.T v z]=[set z|FedererSimple.T tau z].
          by rewrite hAssociatedImage hRange hPlane.
        move=> t.
        change ([set s | FedererSimple.T v s] t <-> [set s | FedererSimple.T tau s] t).
        by rewrite hSets.
      have[c [_ hCoefficient]]:=(proj1 (@simple_associated_equal R h2
        (R_n R nu) m v tau hNonzero hTau hSimpleTau)) hEqual.
      by exists c.
exists tau;split;first exact:hSimpleTau.
split;first exact:hTau.
split;first exact:hPlane.
by split.
Qed.
