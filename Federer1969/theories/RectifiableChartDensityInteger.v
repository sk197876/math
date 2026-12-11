(** Federer (1969), 4.1.28, p. 386:
    the actual compact injective-chart density has
    signed integer source coefficients when the
    original target field has integer Euclidean length.
    All differentials remain on their original domains. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import NormOpenDomainLaws
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps ExteriorGrading ExteriorNorm
  CurrentCoefficientNorms CompactSummableMultivectors CompactSummableMultivectorAmbient
  EuclideanTopScalarCoordinate RectifiableChartDensityUP
  RectifiableCompactChartsUP RectifiableCompactChartLaws EuclideanChartAlmostPullback
  EuclideanLebesgueDimensions HausdorffMeasure MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasurableFunctionUP MeasurablePostcomposition
  MeasurableGraphEquivalence BorelFunctionBasic PartialFunctionUP
  PartialFunctionBasic PartialFunctionPostcomposition VitaliNonmeasurableSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_summable_top_scalar_measurable]: the
    actual source coefficient is measurable by its
    bounded public linear coordinate, 4.1.28, p. 386. *)
Lemma compact_summable_top_scalar_measurable (R : realType) (h2 : (1+1:R)!=0) m
    (zeta : @compact_summable_multivector_space R h2 m m (fun _ => True)
      (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R m)) x)) :
  is_measure_measurable_function (@euclidean_lebesgue_measure R m)
    (partial_function_total (fun x =>
      (@euclidean_top_scalar_coordinate R h2 m
        (@compact_summable_multivector_ambient_value R h2 m m (fun _ => True)
          (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R m)) x)
          zeta x) : real_norm_metric_space (scalar_absolute_value_norm R)))).
Proof.
pose hVN := @current_vector_mass_real_norm R h2 m m.
pose raw := @compact_summable_multivector_ambient_value R h2 m m (fun _ => True)
  (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R m)) x) zeta.
have hContinuous := @norm_bounded_linear_continuous R (exterior_power (R_n R m) m) R^o
  (@current_vector_mass R h2 m m) (fun a : R^o => `|a|) hVN
  (scalar_absolute_value_norm R) (@euclidean_top_scalar_coordinate R h2 m)
  (@euclidean_top_scalar_bounded R h2 m).
have hMeas := @measurable_function_borel_postcomposition R (R_n R m)
  (real_norm_metric_space hVN) (real_norm_metric_space (scalar_absolute_value_norm R))
  (@euclidean_lebesgue_measure R m) (euclidean_lebesgue_is_measure R m)
  (partial_function_total (fun x => (raw x : real_norm_metric_space hVN)))
  (fun v => (@euclidean_top_scalar_coordinate R h2 m v :
    real_norm_metric_space (scalar_absolute_value_norm R)))
  (@compact_summable_multivector_ambient_measurable R h2 m m (fun _ => True)
    (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R m)) x) zeta)
  (continuous_borel_function hContinuous).
apply: (measurable_function_graph_equivalent _ hMeas)=> x a.
rewrite /partial_function_postcompose; split.
- move=> [v [hV hA]]; change (raw x=v) in hV.
  change (@euclidean_top_scalar_coordinate R h2 m (raw x) = a).
  by rewrite hV.
- move=> hA; exists (raw x); by split.
Qed.

(** Source for [rectifiable_chart_density_integer_almost]: the
    source scalar is an integer almost everywhere
    in the chart reduction of 4.1.28, p. 386.
    Outside the actual compact chart it is zero. *)
Theorem rectifiable_chart_density_integer_almost (R : realType)
    (h2 : (1+1:R)!=0) m n (lambda : R)
    (W : set (R_n R n)) (C : set (R_n R m)) (f : R_n R m -> R_n R n)
    (xi : R_n R n -> exterior_power (R_n R n) m) (b : R)
    (zeta : @compact_summable_multivector_space R h2 m m (fun _ => True)
      (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R m)) x)) :
  is_uniform_compact_rectifiable_chart lambda C f -> f @` C `<=` W ->
  @is_rectifiable_chart_density R h2 m n lambda W C f xi b zeta ->
  measure_almost_everywhere_on (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) W
    [set y | exists q : nat, exterior_norm (euclidean_two_nonzero R)
      (@euclidean_inner_productP R n) (xi y)=q%:R] ->
  measure_almost_everywhere (@euclidean_lebesgue_measure R m)
    [set a | @real_integers R (@euclidean_top_scalar_coordinate R h2 m
      (@compact_summable_multivector_ambient_value R h2 m m (fun _ => True)
        (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R m)) x)
        zeta a))].
Proof.
move=> hChart hImage hZeta hInteger.
pose X := R_n R m.
pose H := @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH := @hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose L := @euclidean_lebesgue_measure R m.
pose hL := euclidean_lebesgue_is_measure R m.
pose raw := @compact_summable_multivector_ambient_value R h2 m m (fun _ => True)
  (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R m)) x) zeta.
have hImageInteger : measure_almost_everywhere_on H (f @` C)
    [set y | exists q : nat, exterior_norm (euclidean_two_nonzero R)
      (@euclidean_inner_productP R n) (xi y)=q%:R].
  apply: (measure_null_subset hH _ hInteger)=> y [hy hNot].
  split; first exact: hImage y hy; exact: hNot.
have hIntegerSource := euclidean_chart_almost_pullback
  (uniform_compact_chart_bilipschitz hChart) hImageInteger.
have hBoth := measure_almost_everywhere_and hL
  ((measure_almost_everywhere_on_implication L C _).1 hIntegerSource)
  ((measure_almost_everywhere_on_implication L C _).1 (rectifiable_chart_density_transfer hZeta)).
apply: (measure_almost_everywhere_mono hL _ hBoth)=> a [hInt hGood].
change (@real_integers R (@euclidean_top_scalar_coordinate R h2 m (raw a))).
case: (pselect (C a))=> hA.
- have [q hQ] := hInt hA.
  have [D [_ [_ [_ [_ hNorm]]]]] := hGood hA.
  apply: (@euclidean_top_scalar_integer R h2 m (raw a) q).
  exact: eq_trans hNorm hQ.
- rewrite /raw (rectifiable_chart_density_outside hZeta hA).
  rewrite (lin0 (hom_linear (@euclidean_top_scalar_coordinate R h2 m))).
  exists 0%Z; by rewrite mulr0z.
Qed.
