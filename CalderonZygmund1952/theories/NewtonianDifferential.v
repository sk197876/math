(** OpenAI Lemma 2.4. The regularised Newtonian field and its
    symmetric differential. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From Federer Require Import EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP TopologicalBorel
  EuclideanClosedBallCompact.
From Federer Require Import TensorUP Hom FiniteCoordinates RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityBilinear
  NormDifferentialScalarProduct NormRegularityOperations NormDifferentialSubtraction
  FiniteNormEquivalence SmoothCompactSet NormCompactScalarSummability
  EuclideanDistributionMeasureContext CompactScalarKernelDirectional
  CompactScalarDirectionalIntegralZero EllipticMixedDirectionals.
From Federer Require Import NormHigherCurveDerivativeUP
  ContinuousMultilinearSealed ScalarSmoothSequenceUP ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth.
From Federer Require Import NormDifferentialLinear NormDifferentialArithmetic
  ProductInnerDifferential InnerProductUP LaplacianRadialProfile LaplacianRadialPower
  RealPower RealPowerDifferential RealPowerSuccessor RealPowerLogarithm.
From Federer Require Import NormDifferentialLocal.
From CalderonZygmund1952 Require Import ProfileCutoff CompactPartial RadialDenominator.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NewtonianDifferential.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation field := (@is_norm_class_one_field R V R^o N abs (fun _ => True)).
Local Notation der := (@has_norm_partial_derivative R m R^o abs).
Local Notation ip := (@euclidean_inner_product R m).
Local Notation q := (fun x : V => ip x x).
Local Notation g := (@ScalarUnitCutoff.value R).
Local Notation laws := (@ScalarUnitCutoff.laws R).
Local Notation cls := (norm_class_all_orders hR hR (fun _ => True)).
Local Notation lin := (@scalar_coefficient_linear_map R R^o).
Local Notation dif := (@has_norm_differential R R^o R^o abs abs (fun _ => True)).
Local Notation inside := (@norm_domain_interior R V N (fun _ => True)).
Local Notation T := (@cz_denominator R m).
Local Notation p := (- m%:R / 2 : R).
Local Notation u := (fun x => real_power (T x) p).
Local Notation v := (fun x => real_power (T x) (p-1)).

(** Source for [cz_newtonian]: OpenAI Lemma 2.4 and Federer
    5.2.10, p. 545. The field agrees with x divided by the
    mth power of its norm outside the unit ball. *)
Definition cz_newtonian (j : 'I_m) (x : V) := x j * u x.

Variable d : R -> R.

(** Source for [cz_hessian]: OpenAI Lemma 2.4 and Federer
    5.2.10, p. 545. Here d denotes the cutoff derivative. *)
Definition cz_hessian (i j : 'I_m) (x : V) :=
  (j == i)%:R * u x - x i * x j * (m%:R * v x * (1 + d (q x))).

(** Source for [cz_hessian_symmetric]: OpenAI Lemma 2.4,
    blueprint eq:weak:L2. Both terms are symmetric. *)
Lemma cz_hessian_symmetric i j : cz_hessian i j = cz_hessian j i.
Proof. by apply: funext=> x; rewrite /cz_hessian eq_sym [x i * x j]mulrC. Qed.

(** Source for [cz_newtonian_smooth]: OpenAI Lemma 2.4.
    Both expressions are smooth on the whole space. *)
Lemma cz_newtonian_smooth :
  cls d -> (forall j, smooth (cz_newtonian j)) /\
    forall i j, smooth (cz_hessian i j).
Proof.
move=> sd.
have op : forall x, True -> inside x.
  by move=> x _; exists 1; split=> //; exact: ltr01.
have co (i : 'I_m) : smooth (fun x : V => x i).
  move=> n.
  have cl := norm_class_linear hN hR n op (inner_functional_bounded (e i)).
  by apply: (norm_class_domain_agreement _ cl)=> x _; rewrite inner_functionalE inner_basis_left.
have sp := cz_profile_smooth m p.
split.
- by move=> j n; exact (norm_class_scalar_product (co j n) (sp n)).
move=> i j n.
have sq := @radial_quadratic_smooth R m (fun _ => True) op n.
have sc := norm_class_add (norm_class_constant hN hR 1 n op)
  (norm_class_compose_on (fun _ _ => I) sq (sd n)).
have sv := norm_class_scale m%:R (cz_profile_smooth m (p-1) n).
exact (norm_class_subtract (norm_class_scale (j == i)%:R (sp n))
  (norm_class_scalar_product (norm_class_scalar_product (co i n) (co j n))
    (norm_class_scalar_product sv sc))).
Qed.

(** Source for [cz_newtonian_partial]: OpenAI Lemma 2.4 and
    Federer 5.2.10, p. 545. Apply the product rule and evaluate
    on a coordinate vector. *)
Lemma cz_newtonian_partial (i j : 'I_m) :
  (forall z, dif g z (lin (d z))) ->
  cz_partial i (cz_newtonian j) (cz_hessian i j).
Proof.
move=> dg x.
have op : inside x by exists 1; split=> //; exact: ltr01.
have [L [dl el]] := @cz_profile_differential R m p x _ (dg (q x)).
have dc : diff (fun z : V => z j) x (inner_functional (e j)).
  have de := norm_differential_linear hN hR op (inner_functional_bounded (e j)).
  by apply: (norm_differential_domain_agreement hN _ de)=> y _;
    rewrite inner_functionalE inner_basis_left.
have dp := norm_differential_scalar_product hN hR dc dl.
have de := norm_differential_partial hN hR dp i.
have eq : e i j = (j == i)%:R by rewrite ffunE; case: ifP.
rewrite /scalar_vector_product_linear_term hom_addE hom_compE (hom_scaleE _ L)
  el inner_functionalE inner_basis_left eq inner_basis_right in de.
have id : (j == i)%:R * u x + x j * (p * v x * (1+d (q x)) * 2 * x i) =
    cz_hessian i j x by rewrite /cz_hessian; field.
rewrite -id; exact de.
Qed.

End NewtonianDifferential.
