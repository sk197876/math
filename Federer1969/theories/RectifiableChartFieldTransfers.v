(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 388:
    derive the source density and tangent transfer
    almost everywhere from the original field and
    the compact charts of 3.2.18. Earlier
    3.2.19 supplies the actual chart tangent;
    no differentiability hypothesis is added to xi. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import EuclideanLinearMaps
  ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct ExteriorGrading ExteriorMaps FiniteExteriorPowers ExteriorNorm AssociatedSubspace
  EuclideanLinearJacobian CurrentCoefficientNorms EuclideanTopCurrentMass SmoothCompactSet
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureApproximateTangentUP HausdorffMeasure EuclideanLebesgueDimensions
  LipschitzUP LipschitzBasic RectifiableSetUP RectifiableCompactChartsUP
  RectifiableCompactChartLaws RectifiableDifferentialChartUP
  RectifiableParameterChartPoints EuclideanChartAlmostPullback
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus RectifiableChartPullbackAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [rectifiable_chart_field_transfers_almost]: the first
    source-density transfer equation in 4.1.30,
    p. 388, holds almost everywhere on
    each original compact parameter chart. The exact
    tangent plane and the norm of the
    real density are conclusions from the original hypotheses. *)
Theorem rectifiable_chart_field_transfers_almost (R:realType)
    (h2:(1+1:R)!=0) m n (lambda:R)
    (U:set (R_n R n))
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (C:set (R_n R m)) (f:R_n R m->R_n R n)
    (zeta:R_n R m->exterior_power (R_n R m) m):
  1<lambda->@is_current_rectifiable_field R h2 n m U K xi->
  is_uniform_compact_rectifiable_chart lambda C f->
  f @` C `<=` current_rectifiable_field_locus xi->
  (forall a,C a->forall D:Hom (R_n R m) (R_n R n),
    has_norm_differential (inner_norm (@euclidean_inner_productP R m))
      (inner_norm (@euclidean_inner_productP R n)) setT f a D->
    zeta a=rectifiable_chart_scalar_coefficient D (xi (f a))*:
      e_lambda (@coordinate_basis R m) (ord_tuple m))->
  measure_almost_everywhere_on (@euclidean_lebesgue_measure R m) C [set a|
    exists D:Hom (R_n R m) (R_n R n),
      has_norm_differential (inner_norm (@euclidean_inner_productP R m))
        (inner_norm (@euclidean_inner_productP R n)) setT f a D /\ injective D /\
      measure_approximate_tangent_cone (inner_norm_real_norm (@euclidean_inner_productP R n))
        (measure_restrict (@hausdorff_measure R
          (inner_metric_space (@euclidean_inner_productP R n)) m)
          (current_rectifiable_field_locus xi)) m (f a)=range D /\
      exterior_power_map (hom_as_linear D) m (zeta a)=
        euclidean_linear_jacobian m D*:xi (f a) /\
      @current_vector_mass R h2 m m (zeta a)=exterior_norm (euclidean_two_nonzero R)
        (@euclidean_inner_productP R n) (xi (f a))].
Proof.
move=>hLambda hXi hChart hImage hZeta.
pose X:=R_n R m.
pose Y:=R_n R n.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose L:=@euclidean_lebesgue_measure R m.
pose hL:=euclidean_lebesgue_is_measure R m.
pose W:=current_rectifiable_field_locus xi.
pose P:=[set y|simple (xi y) /\
  measure_approximate_tangent_cone (inner_norm_real_norm (@euclidean_inner_productP R n))
    (measure_restrict H W) m y=[set v|FedererSimple.T (xi y) v]].
have hImageAE:measure_almost_everywhere_on H (f @` C) P.
  apply:(measure_null_subset hH _ (current_rectifiable_field_tangent hXi)).
  move=>y [hy hNot];split;first exact:hImage y hy;exact:hNot.
have hXiParameters:=euclidean_chart_almost_pullback
  (uniform_compact_chart_bilipschitz hChart) hImageAE.
pose F:=fun _ : Y=>(0:R_n R 0%N).
have hF:@is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R 0%N)) setT F.
  apply:metric_lipschitz_of_bound.
  exact:least_metric_lipschitz_bound (metric_lipschitz_constant_map setT
    (0:inner_metric_space (@euclidean_inner_productP R 0%N))).
have hChartParameters:=@rectifiable_parameter_chart_points_almost R m n 0%N
  lambda W C f F hLambda hChart hImage
  (@current_rectifiable_locus_measurable R h2 n m U K xi hXi)
  (current_rectifiable_field_rectifiable hXi).2 hF.
have hBoth:=measure_almost_everywhere_and hL
  ((measure_almost_everywhere_on_implication L C _).1 hXiParameters)
  ((measure_almost_everywhere_on_implication L C _).1 hChartParameters).
apply:(measure_almost_everywhere_on_implication L C _).2.
apply:(measure_almost_everywhere_mono hL _ hBoth)=>a [hXiPoint hChartPoint] hA.
have hGood:=hXiPoint hA.
have[a0 [D [G [d [hA0 [hPoint [hInjective [hD [hG [hCone hRest]]]]]]]]]]:=hChartPoint hA.
have hSame:a0=a:=uniform_compact_chart_injective hChart hA0 hA hPoint.
rewrite hSame in hD.
have hInput:xi (f a)!=0->simple (xi (f a)) /\
    [set v|FedererSimple.T (xi (f a)) v]=range D.
  move=>_;split;first exact:hGood.1.
  exact:eq_trans (esym hGood.2) hCone.
have[hTransfer hNorm]:=rectifiable_chart_pullback_algebra hInjective hInput.
exists D;split;first exact:hD.
split;first exact:hInjective.
split;first exact:hCone.
split.
- rewrite (@hZeta a hA D hD);exact:hTransfer.
- rewrite (@hZeta a hA D hD)
    (real_seminorm_scale (@current_vector_mass_real_norm R h2 m m).1)
    euclidean_top_current_vector_mass_one mulr1.
  exact:(rectifiable_chart_scalar_reconstruction hInjective hInput).2.
Qed.
