(** Federer (1969), 4.1.28, p. 386. Define the two sign sets using
    the actual nonzero-Jacobian differential. The target field need
    only be Hausdorff measurable. The positive-Jacobian pullback of
    3.2.5(1), p. 245, gives Lebesgue measurability for a Lipschitz
    map, even when the inverse on C has no Lipschitz bound. *)
From mathcomp Require Import all_boot all_order all_algebra functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP ModuleQuotient GrassmannAbbreviations
  RealNormUP NormMetric NormDifferentialUP NormDifferential NormDifferentialDirectional
  InnerNorm InnerMetric InnerNormInequalities HilbertFormCompactness
  FiniteCoordinates EuclideanInnerProduct EuclideanLinearMaps EuclideanHomOperator
  InnerExterior InnerExteriorPositivity ExteriorIndices ExteriorGrading FiniteExteriorPowers
  FiniteOrdinalBasis LinearBasis InnerSpaceCountableBase NormMetricScaleContinuity
  EuclideanLinearJacobian EuclideanCartesianLinear ExteriorMaps ExteriorMapNormContinuity InnerUnitNormalization
  EuclideanWholeDifferentialMeasurable EuclideanDifferentialOrientation
  EuclideanDifferentialOrientationContinuity PositiveJacobianPullbackMeasurable
  BorelAreaSelection PositiveJacobianImageNull InjectiveDifferentialPieceUP
  LipschitzUP HausdorffMeasure EuclideanLebesgueDimensions MeasurableFunctionUP
  TopologicalProductMaps TopologicalBorel BorelRegularMeasureUP
  ContinuousEqualizerClosed PartialFunctionUP PartialFunctionBasic
  PartialFunctionPostcomposition PartialFunctionPreimages PartialFunctionPair
  PartialZeroExtension PartialZeroExtensionLaws MeasurablePostcomposition
  CountableBaseMeasurablePair MeasurableFunctionBorel MeasureUP MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ChartSigns.
Variable R : realType.
Variables m n : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation MX := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation MY := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation V := (exterior_power Y m).
Local Notation hE := (@exterior_inner_productP R (euclidean_two_nonzero R) Y
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m).
Local Notation EI := (inner_metric_space hE).
Local Notation EN := (inner_norm hE).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R MY m).
Variables (C : set X) (f : X -> Y) (xi : Y -> V).

(** Source for [rectifiable_chart_differential_sign]: the printed
    defining equality for C_i in 4.1.28, p. 386. On the actual
    positive-Jacobian domain, the normalized top differential word
    is the original exterior word divided by its Jacobian. *)
Definition rectifiable_chart_differential_sign (s : R) : set X :=
  [set x | C x /\ exists D : Hom X Y,
    has_norm_differential NX NY setT f x D /\ injective D /\
    euclidean_differential_orientation D = s *: xi (f x)].

(** Source for [rectifiable_chart_orientation_quotient]: the
    quotient of the exterior image of the standard top word by the
    Jacobian in the definition of C_i, Federer 4.1.28, p. 386. *)
Lemma rectifiable_chart_orientation_quotient (D : Hom X Y) :
  euclidean_differential_orientation D =
    (euclidean_linear_jacobian m D)^-1 *:
      exterior_power_map (hom_as_linear D) m
        (e_lambda (@coordinate_basis R m) (ord_tuple m)).
Proof.
have hw : exterior_power_map (hom_as_linear D) m
    (e_lambda (@coordinate_basis R m) (ord_tuple m)) = euclidean_differential_top_word D.
  exact: exterior_power_map_e_lambda.
by rewrite hw /euclidean_differential_orientation /inner_unit_normalization
  /euclidean_differential_top_word euclidean_linear_jacobian_top_word.
Qed.

(** Source for [rectifiable_chart_differential_sign_measurable]: the
    positive and negative parameter pieces used for the two actual
    characteristic currents in 4.1.28, p. 386. Only measurability
    of C and the original Lipschitz and field hypotheses are used. *)
Theorem rectifiable_chart_differential_sign_measurable (s : R) :
  measure_measurable L C -> @is_metric_lipschitz R MX MY setT f ->
  is_measure_measurable_function H
    (partial_function_total (fun y => (xi y : EI))) ->
  measure_measurable L (rectifiable_chart_differential_sign s).
Proof.
move=> hC hLip hXi.
pose hL := euclidean_lebesgue_is_measure R m.
pose J := positive_euclidean_jacobian_locus f.
pose diff := norm_differential hNX hNY setT f.
pose ori := partial_function_postcompose diff
  (fun D => (euclidean_differential_orientation D : EI)).
pose xiF := partial_function_zero_extension (0 : EI) J
  (partial_function_total (fun x => (xi (f x) : EI))).
have hOri := measurable_function_borel_postcomposition hL
  (@euclidean_whole_differential_measurable R m n f hLip)
  (@euclidean_differential_orientation_borel R m n).
have hXiF := @positive_jacobian_pullback_measurable R m n EI 0 f xi hLip hXi.
pose e := @finite_e_lambda R n Y (@coordinate_basis R n) m.
have he : is_basis e := @finite_e_lambda_basis R n Y (@coordinate_basis R n)
  (@coordinate_basisP R n) (euclidean_two_nonzero R) m.
pose b := fun i : 'I_#|{:Lambda n m}| => e (enum_val i).
have hb : is_basis b := finite_ordinal_basis he.
have [O hO] := @inner_space_countable_open_base R V _ hE _ b hb.
have hPair := countable_base_measurable_pair hL hO hO hOri hXiF.
pose E := [set p : EI * EI | p.1 = s *: p.2].
have hScale : continuous (fun z : EI => (s *: z : EI)).
  apply: (@metric_fixed_lipschitz_continuous R EI EI _ `|s| (normr_ge0 s)).
  move=> x y; change (EN (s *: x - s *: y) <= `|s| * EN (x-y)).
  by rewrite -scalerBr (real_seminorm_scale (inner_norm_real_norm hE).1).
have hEClosed : closed E.
  apply: (@continuous_equalizer_closed [the topologicalType of (EI * EI)%type] EI _ _
    (@metric_hausdorff R EI) (@first_projection_continuous EI EI)).
  move=> p; exact: continuous_comp (@second_projection_continuous EI EI p) (hScale p.2).
have hCompare : measure_measurable L (partial_function_preimage (partial_function_pair ori xiF) E).
  exact (@measurable_function_borel_preimage R MX [the topologicalType of (EI * EI)%type]
    L hL (partial_function_pair ori xiF) hPair E (closed_borel_set hEClosed)).
have hJ : measure_measurable L J.
  exact (@borel_regular_borel_measurable R MX L hL
    (euclidean_lebesgue_borel_regular R m) J (positive_jacobian_locus_borel hLip)).
have hSets : rectifiable_chart_differential_sign s =
    (C `&` J) `&` partial_function_preimage (partial_function_pair ori xiF) E.
  apply/seteqP; split=> x.
  - move=> [hx [D [hD [hi hSign]]]].
    have hJx : J x by rewrite /J positive_jacobian_injective_locus; exists D; split.
    split; first by split.
    exists (euclidean_differential_orientation D, xi (f x)); split; last exact: hSign.
    split.
    + exists D; split; last reflexivity.
      exact: (norm_differential_graph hNX hNY setT f x D).2 hD.
    + rewrite /xiF (@partial_function_zero_extension_on X EI 0 J _ x _ hJx).
      reflexivity.
  - move=> [[hx hJx] [[u v] [[[D [hGraph hU]] hV] hEuv]]].
    have hD := (norm_differential_graph hNX hNY setT f x D).1 hGraph.
    have [D' [hD' hi]] : injective_differential_locus f x.
      by rewrite -positive_jacobian_injective_locus.
    have heq := @norm_differential_unique R X Y NX NY hNX hNY setT f x D D' hD hD'.
    have hv : xi (f x) = v.
      move: hV; rewrite /xiF (@partial_function_zero_extension_on X EI 0 J _ x _ hJx).
      by [].
    split; first exact: hx.
    exists D; split; first exact: hD.
    split; first by rewrite heq.
    change (u = s *: v) in hEuv.
    by rewrite hU hv.
rewrite hSets.
exact (@measure_measurable_intersection R MX L hL (C `&` J)
  (partial_function_preimage (partial_function_pair ori xiF) E)
  (@measure_measurable_intersection R MX L hL C J hC hJ) hCompare).
Qed.
End ChartSigns.
