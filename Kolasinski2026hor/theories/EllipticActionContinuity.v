(** MK2, Definition 6.2, p. 16. The integral action on the
    gradient of a test function defines an actual distribution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts EuclideanHomOperator EuclideanHomCompositionBound HomSpaceTopology
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLocalAgreement CurrentMapDifferential
  NormDifferentialLinear NormOpenDomainLaws NormBoundedLinearTopology NormHigherDifferentialFirst NormOperatorNormUP
  ContinuousMultilinearOne ContinuousMultilinearSealed ContinuousMultilinearUP
  SmoothCompactSet SmoothTestSpaces SmoothFunctionSupport SmoothFunctionSpaceUP
  SmoothTestEvaluation SmoothFunctionDerivativesUP SmoothDerivativeSeminormUP
  SmoothFunctionSeminormFamily SmoothTestTopology
  LinearSubspaceRepresentationUP DistributionLocalBound Distributions
  NormOpenTopology OpenFamilyTopologyUP ContinuousRealDual
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic TotalScalarCutoff
  RealIntegralLinearMapExistence VectorDaniellPairingMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EllipticActionContinuity.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation TX := (real_norm_metric_space GX).
Variables U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation E := (@distribution_smooth_space R X Y NX NY GX GY U hU).
Local Notation ev := (@distribution_smooth_value R X Y NX NY GX GY U hU).
Local Notation hE := (@distribution_smooth_laws R X Y NX NY GX GY U hU).
Local Notation D := (@distribution_smooth_derivatives R X Y NX NY GX GY U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X Y NX NY GX GY U hU).
Local Notation KIndex := (smooth_compact_set GX U).
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation value := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation Z j := (@ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ze j := (@ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation op1 := (@continuous_multilinear_one_evaluation R X Y (Z 1%N)
  NX NY (ze 1%N) (ZN 1%N) (hZ 1%N)).
Local Notation jet theta x := (D 1%N x (smooth_test_inclusion hE theta)).
Local Notation grad theta x := (op1 (jet theta x)).
Local Notation nu := (smooth_function_derivative_seminorm hD).
Local Notation SO := (smooth_test_opens hE hD).
Local Notation hSO := (smooth_test_final_topology_laws hE hD).1.
Local Notation supp f := (@smooth_function_support R X Y NX GX U E ev f).

(** The linear map on the original test space is represented by
    its classical gradient at every point of the open domain. *)
Lemma mk2_6_2_test_gradient_value (theta : DT) x :
  U x -> grad theta x = @current_map_differential R m k U (tv theta) x.
Proof.
move=> hx; symmetry; apply: current_map_differential_unique.
apply: (@norm_higher_differential_first R X Y NX NY GX GY
  (fun j => Z j) (fun j => ze j) (fun j => ZN j) (fun j => hZ j)
  U (tv theta) x (jet theta x)).1.
exact: (smooth_derivative_exact hD 1%N (smooth_test_inclusion hE theta) hx).
Qed.

Local Lemma gradient_off_compact (K : KIndex) (theta : DT) x :
  supp (smooth_test_inclusion hE theta) `<=` smooth_compact_carrier K ->
  ~ smooth_compact_carrier K x -> grad theta x = 0.
Proof.
move=> hSupp hx.
case: (pselect (U x))=> hUx; last first.
  by rewrite (smooth_derivative_outside hD 1%N (smooth_test_inclusion hE theta) hUx) linear0.
rewrite mk2_6_2_test_gradient_value //.
have hOff := (smooth_function_compact_support_iff hE K (smooth_test_inclusion hE theta)).1 hSupp.
have hClosed : @closed TX (smooth_compact_carrier K).
  exact: (compact_closed (@metric_hausdorff R TX) (smooth_compact_is_compact K)).
have hOpen : @open TX (~` smooth_compact_carrier K) := closed_openC hClosed.
have hNear : nbhs (x : TX) (~` smooth_compact_carrier K).
  by rewrite openE in hOpen; exact: hOpen x hx.
have [r [hr hBall]] := (@norm_domain_interior_neighbourhood R X NX GX
  (~` smooth_compact_carrier K) x).2 hNear.
have hdConst : has_norm_differential NX NY U (fun _ => 0) x (0 : Hom X Y).
  exact (@norm_differential_constant R X Y NX NY GX GY U x 0 (@hU x hUx)).
have hEq v : NX v < r -> U (x+v) -> (0 : Y) = tv theta (x+v).
  move=> hv _; symmetry; exact: hOff (hBall v hv).
exact: (@current_map_differential_unique R m k U (tv theta) x 0
  (@norm_differential_local_agreement R X Y NX NY GX U U (fun _ => 0)
    (tv theta) x 0 r hr (fun v _ => iff_refl (U (x+v))) hEq hdConst)).
Qed.

Local Lemma gradient_on_compact (K : KIndex) (theta : DT) x :
  smooth_compact_carrier K x ->
  NH (grad theta x) <= Num.sqrt m%:R * nu K 1%N (smooth_test_inclusion hE theta).
Proof.
move=> hx.
have hOp : euclidean_operator_norm (grad theta x) <= ZN 1%N (jet theta x).
  have hOp := continuous_multilinear_one_norm_laws (hZ 1%N) (jet theta x).
  exact: (@hom_operator_norm_least R X Y _ _ hX hY m
    (@coordinate_basis R m) (@coordinate_basisP R m) (grad theta x) _
    (norm_operator_nonnegative hOp) (norm_operator_bound hOp)).
have hJet := smooth_derivative_seminorm_bound
  (smooth_function_derivative_seminorm_laws hD K 1%N) (smooth_test_inclusion hE theta)
  (leqnn 1%N) hx.
apply: le_trans (euclidean_hilbert_le_dimension_operator_norm (grad theta x)) _.
exact: (@ler_wpM2l R (Num.sqrt m%:R) (sqrtr_ge0 _) _ _ (le_trans hOp hJet)).
Qed.

Variables (mu : set T -> \bar R) (F : X -> Hom H R^o) (W : X -> R).
Hypothesis hm : is_measure mu.
Hypothesis hW0 : forall x, 0 <= W x.
Hypothesis hW : forall x t, `|F x t| <= W x * NH t.
Local Notation pair theta := (fun x : T => - F x (grad theta x)).
Hypothesis hMeas : forall theta, is_measure_measurable_function mu (real_total_integrand (pair theta)).
Hypothesis hLoc : forall K : KIndex, exists a : R, is_measure_integral mu
  (real_total_integrand (total_scalar_cutoff (smooth_compact_carrier K) W)) a%:E.

Local Lemma gradient_pairing_bound (K : KIndex) (theta : DT) a :
  supp (smooth_test_inclusion hE theta) `<=` smooth_compact_carrier K ->
  is_measure_integral mu
    (real_total_integrand (total_scalar_cutoff (smooth_compact_carrier K) W)) a%:E ->
  exists c : R, is_measure_integral mu (real_total_integrand (pair theta)) c%:E /\
    `|c| <= (a * Num.sqrt m%:R) * nu K 1%N (smooth_test_inclusion hE theta).
Proof.
move=> hSupp hInt.
pose C := Num.sqrt m%:R * nu K 1%N (smooth_test_inclusion hE theta).
pose w := total_scalar_cutoff (smooth_compact_carrier K) W.
have hScale := @real_total_integral_scale R T mu hm w a C hInt.
have hBound x : `|pair theta x| <= C * w x.
  rewrite normrN.
  case: (pselect (smooth_compact_carrier K x))=> hx.
    rewrite /w total_scalar_cutoff_on // mulrC /C.
    exact: le_trans (hW x _) (ler_wpM2l (hW0 x) (gradient_on_compact theta hx)).
  rewrite /w total_scalar_cutoff_off // mulr0 (gradient_off_compact hSupp hx) linear0 normr0.
  exact: lexx.
have [c [hc hb]] := real_total_dominated_integral hm (hMeas theta) hScale hBound.
exists c; split=> //.
by rewrite /C mulrC mulrA in hb.
Qed.

(** A locally integrable bound for the flux gives continuity for
    the fixed-support topology of Federer's original test space. *)
Theorem mk2_6_2_distribution_from_gradient_pairing :
  exists S : DD, forall theta, is_measure_integral mu
    (real_total_integrand (pair theta)) (value S theta)%:E.
Proof.
have hF c (f g : DT) x : pair (c*:f+g) x = c * pair f x + pair g x.
  have e : grad (c*:f+g) x = c*:grad f x+grad g x by rewrite !linearP.
  have h := hom_linear (F x) c (grad f x) (grad g x).
  change (F x (c*:grad f x+grad g x) = c * F x (grad f x) + F x (grad g x)) in h.
  rewrite e h; ring.
have hFinite (theta : DT) : exists c : R, is_measure_integral mu
    (real_total_integrand (pair theta)) c%:E.
  have [K hK] := smooth_test_support_bound hE theta.
  have [a ha] := hLoc K.
  have [c [hc _]] := gradient_pairing_bound hK ha.
  by exists c.
have [L hL] := @real_integral_linear_map_exists R T DT mu hm (fun theta => pair theta) hF hFinite.
have hLC : open_family_continuous SO (norm_open_family (@scalar_absolute_value_norm R)) L.
  apply: (@distribution_continuity_local_bound R X Y NX NY GX GY U hU E ev hE D hD L).2=> K.
  have [a ha] := hLoc K.
  pose A := Num.max 0 (a * Num.sqrt m%:R).
  have hA : 0 <= A by rewrite /A le_max lexx.
  exists 1%N, (Num.bound A)=> f.
  pose theta := smooth_test_step hE K f.
  have hSupp : supp (smooth_test_inclusion hE theta) `<=` smooth_compact_carrier K.
    rewrite /theta smooth_test_step_evaluation.
    exact: (subspace_representation_member (smooth_fixed_test_space_laws hE K) f).
  have [c [hc hb]] := gradient_pairing_bound hSupp ha.
  have e : L theta = c := EFin_inj (measure_integral_unique (hL theta) hc).
  rewrite e; apply: le_trans hb _.
  rewrite /theta smooth_test_step_evaluation.
  have hNat : a * Num.sqrt m%:R <= (Num.bound A)%:R.
    apply: le_trans (_ : _ <= A) (ltW (archi_boundP hA)).
    by rewrite /A le_max lexx orbT.
  apply: ler_wpM2r _ hNat.
  exact: (smooth_derivative_seminorm_nonnegative (smooth_function_derivative_seminorm_laws hD K 1%N)).
have [S hEval] := @continuous_real_dual_represents R DT SO hSO L hLC.
exists S=> theta.
change (is_measure_integral mu (real_total_integrand (pair theta))
  ((@continuous_real_dual_evaluation R DT SO hSO S) theta)%:E).
by rewrite hEval.
Qed.
End EllipticActionContinuity.
