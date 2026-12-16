(** Menne (2013), second reduction in the proof of Theorem 3.4.
    Move the coefficient error to the represented load of
    the frozen Laplace equation and bound its actual Lp norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanRankOneInner FiniteCoordinates HomCompositionDeterminant Hom
  InnerNorm InnerMetric HilbertFormCompactness RealMetricBackground BorelFunctionUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticTestExtension CurrentMapDifferential
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction MeasurableFunctionUP MeasurableAlmostModification
  PartialFunctionBasic SummableRealFunctionUP SummableIncreasingLimits
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From Giusti2003 Require Import BoundaryDivergenceCoefficientFlux BoundaryFreezeDivergenceEquation
  BoundarySmoothTestMoments BoundaryVolumeLoad.
From Menne2013 Require Import NearIdentityLoadNorm NearIdentityLoad.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorCorrectedLaplaceData.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set T.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation Meas F := (is_measure_measurable_function mu (partial_function_total (F : T -> HT))).
Local Notation I F b := (is_measure_integral mu (real_total_integrand F) b%:E).
Local Notation Sq F := (fun x : T => (N (F x))^+2).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 (fun t : R^o => `|t|) 2).
Local Notation d W phi := (@current_map_differential R m k W phi).
Variable p : R.
Local Notation L F := (total_scalar_lp mu p%:E (fun x : T => N (F x))).
Local Notation norm F := (finite_total_scalar_lp_norm mu p%:E (fun x : T => N (F x))).
Variables (A0 : A) (Afield : X -> A).
Hypotheses (hA0 : forall v w, elliptic_form_value A0 v w=dot v w)
  (hB : forall v w, is_borel_function (fun x : T => (elliptic_form_value (Afield x) v w : RT))).

Theorem menne_3_4_corrected_laplace_data (F load : X -> H) b delta :
  0 <= delta -> (forall x, U x -> (op (A0-Afield x)%R <= delta%:E)%E) ->
  Meas F -> I (Sq F) b -> Meas load -> L F -> L load ->
  (forall phi, is_elliptic_system_test U phi ->
    exists l, I (fun x => elliptic_form_value (Afield x) (F x) (d U phi x)) l /\
      I (fun x => dot (load x) (d U phi x)) l) ->
  let G x := load x + @giusti_10_42_divergence_flux R m k (A0-Afield x) (F x) in
  Meas G /\ L G /\ norm G <= norm load+delta*norm F /\
  forall phi, is_elliptic_system_test U phi ->
    exists l, I (fun x => dot (F x) (d U phi x)) l /\ I (fun x => dot (G x) (d U phi x)) l.
Proof.
move=> hd hA hF hb hLoad hFL hLoadL hEq G.
have [hG [hGL hNorm]] := @menne_3_2_corrected_load_norm R n k U p delta A0 Afield F load b
  hd hA hB hF hb hLoad hFL hLoadL.
split; first exact hG.
split; first exact hGL.
split; first exact hNorm.
apply: (@menne_3_2_laplace_equation_with_corrected_load R m k U A0 Afield F load hA0 hEq).
move=> phi hPhi.
have hDelta := @giusti_10_42_frozen_difference_borel R n k Afield A0 hB.
pose flux x := @giusti_10_42_divergence_flux R m k (A0-Afield x) (F x).
have [hFlux [a [ha _]]] := @giusti_10_42_divergence_flux_square_moment R m k U
  (fun x => A0-Afield x) F hDelta delta b hd hA hF hb.
have [_ [c [hD0 hC0]]] := @giusti_10_3_smooth_test_quadratic_moments R m k U phi hPhi.
have hAE := @measure_restrict_almost_everywhere_set R T Leb hLeb U.
have hSame := (@elliptic_test_restricted_gradient R m k U phi hPhi).1.
have hE : measure_almost_everywhere mu [set x : T | d setT phi x = d U phi x].
  by apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAE)=> x hx; exact: hSame.
have hDM : Meas (d U phi).
  apply: (@measurable_function_almost_equal R T HT mu hm _ _ hD0).
  by apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hE)=> x hx; exists (d U phi x).
have hc : I (Sq (d U phi)) c.
  apply: (@summable_total_almost_equal_integral R T mu hm _ _ _ hC0).
  by apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hE)=> x hx;
    change ((N (d setT phi x))^+2=(N (d U phi x))^+2); rewrite hx.
have hBase := @hom_rank_one_baseP R X Y m k ex
  (@coordinate_basisP R m) ey (@coordinate_basisP R k).
have [l [hl _]] := @giusti_10_1_volume_load_of_square_bound R T H dot hH _ _ hBase mu hm
  flux (d U phi) a c c hFlux hDM ha hc (lexx _).
exists l.
apply: (measure_integral_graph_equivalent _ hl)=> x y.
by rewrite !real_total_integrand_graph /flux giusti_10_42_divergence_flux_pairing.
Qed.
End InteriorCorrectedLaplaceData.
