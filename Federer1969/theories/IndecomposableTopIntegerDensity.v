(** Federer (1969), 4.2.25(g), p. 423. A positive-dimensional integral
    top current has the signed integer Lebesgue density to which the
    superlevel formulas of 4.5.9(13), pp. 483 and 489, apply. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormMetricScaleContinuity RealMetricBackground InnerNorm InnerMetric
  HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  SmoothCompactSet CurrentSpaces CurrentMassSealed NormalCurrentsUP
  CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentCharacterisationUP
  RectifiableIntegerTangentEquivalence
  IntegerTangentDensityMassData EuclideanTopScalarCoordinate
  HausdorffMeasure EuclideanLebesgueDimensions EuclideanHausdorffLebesgue
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureLpMembershipUP MeasurableNormedFunctionUP MeasurableTotalBasic
  MeasurableFunctionUP
  MeasureStepIntegralIdentification BorelFunctionBasic PartialFunctionBasic
  SummableRealFunctionUP VitaliNonmeasurableSet NormalTopCoefficient
  SubgraphCurrentStatement SubgraphSmoothingFunction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IndecomposableTopIntegerDensity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation V := (exterior_power Z n).
Local Notation VN := (@current_vector_mass R h2 n n).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n n).
Local Notation VM := (real_norm_metric_space hVN).
Local Notation coord := (@euclidean_top_scalar_coordinate R h2 n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation H := (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R n)) n).
Local Notation top := (@normal_top_unit_vector R n).
Local Notation M := (@CurrentMass.value R h2 n n setT hV).

(** Source for [indecomposable_top_integer_density]: the signed
    integer input to the superlevel argument of Federer 4.2.25(g),
    p. 423, comes from 4.1.28, pp. 385–386, and H^n = L^n of 2.10.35,
    p. 197. It has the original action and mass on the whole base. *)
Theorem indecomposable_top_integer_density (T : C) :
  @is_integral_current R h2 n setT hV n T ->
  exists (f : Z -> R) (K : smooth_compact_set hNZ setT),
    [ /\ @subgraph_current_hypotheses R h2 n T f,
      measure_almost_everywhere Leb [set x | @real_integers R (f x)],
      (forall x, ~ smooth_compact_carrier K x -> f x = 0) &
      is_measure_integral Leb (real_total_integrand (fun x => `|f x|)) (M T)].
Proof.
move=> [K hTK].
have hNK := @integral_current_normal_supported R h2 n setT hV K n T hTK.
have hRK := @integral_current_is_rectifiable_supported R h2 n setT hV
  K n T hTK.
have hRect : @is_rectifiable_current R h2 n setT hV n T by exists K.
have hCharacter := (@rectifiable_integer_tangent_equivalence R h2 n n setT
  hV T (ltn0Sn d) hNK.1.2).1 hRect.
have [B [g [_ [_ [hSupport [hOff [hLp [hNorm [_ [hAction hGeometry]]]]]]]]]] :=
  @integer_tangent_density_mass_data R h2 n n setT hV T hCharacter.
have eHL : H = Leb.
  apply: funext=> A.
  exact: (@euclidean_hausdorff_spherical_lebesgue R n A).1.
rewrite eHL in hLp hNorm hAction hGeometry.
pose f := fun x : Z => coord (g x).
have hm := euclidean_lebesgue_is_measure R n.
have hContinuous : continuous (fun v : VM => (coord v : real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R VM (real_line_metric R)
    _ 1 ler01) => v w.
  rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r.
  change (`|coord v - coord w| <= VN (v - w)).
  by rewrite -(linB (hom_linear coord)) -euclidean_top_scalar_mass.
have hScalar := @measurable_total_borel_postcomposition R Z VM
  (real_line_metric R) Leb hm (fun x => (g x : VM))
  (fun v => (coord v : real_line_metric R)) hLp.2.1.1
  (continuous_borel_function hContinuous).
have hMeas : is_measure_measurable_function Leb (real_total_integrand f).
  exact: (@measurable_partial_real_embedding R Z Leb hm
    (partial_function_total (fun x => (f x : real_line_metric R))) hScalar).
have eG : g = (fun x => f x *: top).
  apply: funext=> x.
  exact: (@euclidean_top_scalar_reconstruction R h2 n (g x)).
have hT : @subgraph_current_restriction R h2 n T f.
  apply/subgraph_restriction_density_action.
  by rewrite -eG.
have hfOff x : ~ B x -> f x = 0.
  by move=> hx; rewrite /f (hOff x hx) (lin0 (hom_linear coord)).
have hInteger : measure_almost_everywhere Leb
    [set x | @real_integers R (f x)].
  apply: (measure_null_subset hm _ hGeometry) => x hNot.
  have hxB : B x.
    apply: contrapT => hx; apply: hNot.
    change (@real_integers R (f x)).
    rewrite (hfOff x hx); by exists 0%Z; rewrite mulr0z.
  split; first exact: hxB.
  move=> [q [_ [_ [hQ _]]]]; apply: hNot.
  apply: (@euclidean_top_scalar_integer R h2 n (g x) q).
  by rewrite (@current_top_vector_euclidean_norm R h2 n (g x)).
have eMass : (fun x => VN (g x)) = (fun x => `|f x|).
  apply: funext=> x.
  exact: (@euclidean_top_scalar_mass R h2 n (g x)).
exists f, K; split.
- by split; [exact: hMeas | exact: hT | exact: hNK.1.1].
- exact: hInteger.
- move=> x hx; apply: hfOff => hBx.
  exact: (hx (hNK.2 x (hSupport x hBx))).
by rewrite -eMass.
Qed.
End IndecomposableTopIntegerDensity.
