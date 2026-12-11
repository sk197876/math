(** Giusti (2003), Theorem 10.5, p. 354. On the smaller patch
    the tangential derivative of the actual weak gradient satisfies
    the same constant homogeneous equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP Hom NormDifferentialUP CurrentMapDifferential
  EllipticSystemForms SymmetricForms MeasureUP MeasureRestriction MeasureIntegralUP
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP TotalScalarLpUP RadialHolderExtensionPolar.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundarySquareRestriction BoundaryQuotientComponentBound.
From Giusti2003 Require Import BoundaryHomogeneousVectorEquation BoundaryHomogeneousTestRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHomogeneousFieldDerivative.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation e := (@coordinate_basis R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (P U : set E).
Hypotheses (hUP : U `<=` P) (hUM : measure_measurable Leb U)
  (hU : forall x, U x -> norm_domain_interior NX U x).
Local Notation mu := (measure_restrict Leb P).
Local Notation nu := (measure_restrict Leb U).
Local Notation hn := (measure_restrict_is_measure hLeb U).
Local Notation I rho f a := (is_measure_integral rho (real_total_integrand f) a%:E).
Local Notation M rho f := (is_measure_measurable_function rho (partial_function_total (f : E -> HT))).
Local Notation Sq f := (fun x => (NH (f x))^+2).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation LP := (total_scalar_lp nu (2:R)%:E).
Variable A : S_m H R^o 2.
Local Notation energy F theta := (fun x => elliptic_form_value A (F x) (D theta x)).

Theorem giusti_10_5_homogeneous_weak_partial_of_quadratic_fields (s : 'I_m) (F G : X -> H) (mass b c : R) :
  0 <= mass -> nu setT=mass%:E ->
  M mu F -> I mu (Sq F) b -> M mu G -> I mu (Sq G) c ->
  (forall l z, has_weak_derivative hU (gt_one_coordinate_multiindex s) (fun x => F x (e l) z) (fun x => G x (e l) z)) ->
  (forall theta, is_elliptic_system_test U theta -> I mu (energy F theta) 0) ->
  forall theta, is_elliptic_system_test U theta -> I mu (energy G theta) 0.
Proof.
move=> hMass hMassE hF hb hG hc hDer hEq theta hTheta.
have hLocal (W : X -> H) d : M mu W -> I mu (Sq W) d -> forall l z, LP (fun x => W x (e l) z).
  move=> hW hd l z.
  have [hW0 [d0 [h0 _]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb P U hUP hUM W d hW hd.
  have hd0 : 0 <= d0.
    by move: (@total_integral_nonnegative R E nu _ _ hn (fun x => sqr_ge0 (NH (W x))) h0); rewrite lee_fin.
  exact: (@giusti_10_3_square_moment_entry_bound R E m k nu hn W hW0 d0 (Num.sqrt d0) l z
    (sqrtr_ge0 _) h0 ltac:(by rewrite sqr_sqrtr)).1.
have hVec l z : LP (fun x => F x (e l) z) /\ LP (fun x => G x (e l) z) /\
    has_weak_derivative hU (gt_one_coordinate_multiindex s) (fun x => F x (e l) z) (fun x => G x (e l) z).
  exact (conj (@hLocal F b hF hb l z) (conj (@hLocal G c hG hc l z) (hDer l z))).
have hEq0 f (hf : is_elliptic_system_test U f) : I nu (energy F f) 0.
  exact: (@giusti_10_5_homogeneous_test_restriction R m k P U hUP hUM A F f hf).1 (hEq f hf).
have h := @giusti_10_5_homogeneous_vector_partial R m k U hU hUM A s F G mass hMass hMassE hVec hEq0 theta hTheta.
exact: (@giusti_10_5_homogeneous_test_restriction R m k P U hUP hUM A G theta hTheta).2 h.
Qed.
End BoundaryHomogeneousFieldDerivative.
