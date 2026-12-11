(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 388:
    the real source coefficient is measurable.
    Use the actual Borel chart orientation from
    3.2.25, p. 261, and the finite-dimensional
    measurable inner product. Arbitrary signed real
    multiplicities are retained. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import PartialFunctionPreimages
  ModuleQuotient Hom RealNormUP NormMetric
  NormDifferentialUP NormDifferentialDirectional GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanLinearMaps InnerProductUP InnerNorm InnerMetric
  InnerNormInequalities HilbertFormCompactness InnerExterior InnerExteriorPositivity
  ExteriorIndices ExteriorGrading ExteriorNorm FiniteExteriorPowers FiniteOrdinalBasis
  FiniteNormEquivalence HomeomorphismUP LinearBasis CurrentCoefficientNorms
  RectifiableCompactChartsUP RectifiableChartOrientation
  EuclideanDifferentialOrientation EuclideanDifferentialOrientationContinuity
  PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  MeasurablePostcomposition MeasurableGraphEquivalence BorelFunctionUP
  BorelFunctionBasic BorelRegularMeasureUP HausdorffMeasure
  HausdorffClosedCoverAgreement RealMetricBackground
  FiniteInnerPairingMeasurable RectifiableChartPullbackAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [rectifiable_chart_scalar_measurable_exists]: the
    measurable real coefficient used in the single-chart
    reduction of 4.1.30, p. 388. Its
    value agrees with the exact scalar reconstruction
    at every chart parameter, and Cauchy's bound
    holds before imposing the tangent hypothesis. *)
Theorem rectifiable_chart_scalar_measurable_exists (R:realType)
    (h2:(1+1:R)!=0) m n (lambda:R)
    (C:set (R_n R m)) (f:R_n R m->R_n R n)
    (xi:R_n R n->exterior_power (R_n R n) m):
  0<lambda->is_uniform_compact_rectifiable_chart lambda C f->
  is_measure_measurable_function (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    (partial_function_total (fun y=>(xi y:real_norm_metric_space
      (@current_vector_mass_real_norm R h2 n m))))->
  exists q:R_n R n->R,
    is_measure_measurable_function (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m)
      (partial_function_total (fun y=>(q y:real_line_metric R))) /\
    forall a,C a->forall D:Hom (R_n R m) (R_n R n),
      has_norm_differential (inner_norm (@euclidean_inner_productP R m))
        (inner_norm (@euclidean_inner_productP R n)) setT f a D->
      q (f a)=rectifiable_chart_scalar_coefficient D (xi (f a)) /\
      `|q (f a)|<=exterior_norm (euclidean_two_nonzero R)
        (@euclidean_inner_productP R n) (xi (f a)).
Proof.
move=>hLambda hChart hXi.
pose Y:=R_n R n.
pose V:=exterior_power Y m.
pose B:=@exterior_inner_form R (euclidean_two_nonzero R) Y
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m.
pose hB:=@exterior_inner_productP R (euclidean_two_nonzero R) Y
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose e:=@finite_e_lambda R n Y (@coordinate_basis R n) m.
have he:is_basis e:=@finite_e_lambda_basis R n Y (@coordinate_basis R n)
  (@coordinate_basisP R n) (euclidean_two_nonzero R) m.
pose b:=fun i:'I_#|{:Lambda n m}|=>e (enum_val i).
have hb:is_basis b:=finite_ordinal_basis he.
have hXiInner:is_measure_measurable_function H
    (partial_function_total (fun y=>(xi y:inner_metric_space hB))).
  have hIdentity:=homeomorphism_inverse_continuous
    (@finite_norm_inner_homeomorphism R V B hB _ b hb
      (@current_vector_mass R h2 n m) (@current_vector_mass_real_norm R h2 n m)).
  have hPost:=measurable_function_borel_postcomposition hH hXi
    (continuous_borel_function hIdentity).
  apply:(measurable_function_graph_equivalent _ hPost)=>y v.
  change ((exists w : V, xi y = w /\ w = v) <-> xi y = v).
  split.
  - by move=> [w [hXiW hWV]]; exact: eq_trans hXiW hWV.
  - move=> hValue; exists (xi y); by split.
have[h [hBorel hLocal]]:=uniform_compact_chart_orientation_exists hLambda hChart.
have hHMeas:is_measure_measurable_function H (partial_function_total h).
  constructor.
  - rewrite partial_function_total_domain;exact:measure_almost_everywhere_true hH.
  - move=>A hA;rewrite partial_function_total_preimage.
    exact (@borel_regular_borel_measurable R (inner_metric_space (@euclidean_inner_productP R n))
      H hH (@hausdorff_measure_borel_regular R (inner_metric_space (@euclidean_inner_productP R n)) m)
      (h @^-1` A) (hBorel A hA)).
pose q:=fun y=>B (xi y) (h y).
exists q;split.
- exact:(@finite_inner_total_pairing_measurable R Y V B hB _ b hb H hH xi h
    hXiInner hHMeas).
- move=>a hA D hD.
  have[E [hE [hInjective [hValue [_ hUnit]]]]]:=hLocal a hA.
  have hSame:E=D:=@norm_differential_unique R (R_n R m) Y
    (inner_norm (@euclidean_inner_productP R m))
    (inner_norm (@euclidean_inner_productP R n))
    (inner_norm_real_norm (@euclidean_inner_productP R m))
    (inner_norm_real_norm (@euclidean_inner_productP R n)) setT f a E D hE hD.
  subst E;split.
  + by rewrite /q hValue.
  + have hBound:=@inner_cauchy R V B hB (xi (f a)) (h (f a)).
    change (is_true (`|q (f a)| <=
      exterior_norm (euclidean_two_nonzero R) (@euclidean_inner_productP R n) (xi (f a)) *
      exterior_norm (euclidean_two_nonzero R) (@euclidean_inner_productP R n) (h (f a)))%R) in hBound.
    by rewrite hUnit mulr1 in hBound.
Qed.
