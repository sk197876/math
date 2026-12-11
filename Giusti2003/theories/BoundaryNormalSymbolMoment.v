(** Giusti (2003), equations (10.10) and (10.12).
    The measurable normal block applied to the weak normal
    derivative gives the squared integrand in the right-hand side
    after the tangential terms have been moved across. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology
  num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom
  EuclideanRankOneInner EllipticSystemForms EllipticSymbolOperator SymmetricForms EllipticL2 EllipticL2SquaredIntegral
  TotalScalarLpUP TotalScalarMeasurability DaniellSpaceEmbedding LatticeL1ApproximationLaws
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic
  MeasureAlmostEquality MeasureIntegralAlmostEquality MeasurableAlmostModification ExtendedRealOrderTopology
  RealMetricBackground BorelFunctionUP BorelFunctionBasic MeasurableTotalBasic BorelRegularMeasureUP MeasurableIdentityCriterion
  MeasurableFunctionUP SummableRealFunctionUP PartialFunctionBasic VectorDaniellPairingMeasurability.
From Giusti2003 Require Import DirichletEuclideanMeasurability BoundaryNormalBlock BoundaryNormalEstimate.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalSymbolMoment.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation YT := (inner_metric_space hY).
Local Notation YN := (real_norm_metric_space GY).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation e := (@coordinate_basis R n.+1).
Local Notation v := (@coordinate_basis R k).
Local Notation rank := (@euclidean_rank_one_hom R n.+1 k).
Variable U : set E.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation MS f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation MY f := (is_measure_measurable_function mu (partial_function_total (f : E -> YT))).
Local Notation MYn f := (is_measure_measurable_function mu (partial_function_total (f : E -> YN))).
Local Notation MR g := (is_measure_measurable_function mu (real_total_integrand g)).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Variable A : X -> S_m H R^o 2.
Hypothesis hAB : forall p q, is_borel_function (fun x : E => (elliptic_form_value (A x) p q : RT)).
Variable W : 'I_n.+1 -> 'I_n.+1 -> X -> Y.
Variable load : X -> Y.
Local Notation S f := (fun x => elliptic_symbol (A x) (e ord0) (f x)).
Local Notation N := (W ord0 ord0).
Local Notation b x i j l z := (elliptic_coefficient (A x) i j l z).
Local Notation rhs := (@giusti_10_3_normal_equation_rhs R E n k A W load).

Theorem giusti_10_3_measurable_normal_block :
  (forall z, MS (fun x => N x z)) ->
  measure_almost_everywhere mu
    [set x : E | forall j, (\sum_(i < n.+1) \sum_(l < n.+1) \sum_(z < k)
      b x i j l z * W i l x z) = load x j] ->
  MYn N /\ MR (SqY rhs).
Proof.
move=> hN hEq.
have hNM := @giusti_10_61_euclidean_value_measurable R E k mu hm N hN.
split; first exact: elliptic_inner_norm_measurable hm hNM.
have hE := (@measurable_identity_iff_open_sets R E mu hm).2
  (fun V hV => measure_restrict_measurable U
    (@borel_regular_open_measurable R E _ (@euclidean_lebesgue_borel_regular R n.+1) V hV)).
have hCoeff j z : MS (fun x => b x ord0 j ord0 z).
  apply: (@real_total_scalar_measurable R E mu hm).
  exact: (@measurable_total_borel_postcomposition R E E RT mu hm (fun x => x) _ hE
    (hAB (rank (e ord0) (v j)) (rank (e ord0) (v z)))).
have hTerm j z : MS (fun x => b x ord0 j ord0 z*N x z).
  apply: (@total_scalar_continuous_binary_operation R E mu hm _ _ (fun p => (p.1 * p.2 : RT)))
    (hCoeff j z) (hN z).
  change (continuous (fun p : R^o * R^o => p.1 * p.2)).
  exact: mul_continuous.
have hS j : MS (fun x => S N x j).
  have eS : (fun x => S N x j) = fun x => \sum_(z < k) b x ord0 j ord0 z*N x z.
    by apply: funext=> x; rewrite giusti_10_3_normal_symbol_coordinates.
  rewrite eS.
  have h := @total_scalar_measurable_lattice R E mu hm.
  have hSigma := @lattice_finite_sum_member R E _ h 'I_k (enum 'I_k)
    (fun z x => b x ord0 j ord0 z*N x z) (@measurable_total_constant R E ST mu hm 0)
    (fun z _ => hTerm j z).
  have eSigma : (fun x => \sum_(z <- enum 'I_k) b x ord0 j ord0 z*N x z) =
      fun x => \sum_(z < k) b x ord0 j ord0 z*N x z.
    by apply: funext=> x; rewrite big_enum.
  by rewrite eSigma in hSigma.
have hSM := @giusti_10_61_euclidean_value_measurable R E k mu hm (S N) hS.
have hRI : MR (SqY (S N)) := (@elliptic_total_l2_squared_integral R E mu Y dotY hY (S N) hm hSM).1.
have hRight : measure_almost_everywhere mu [set x : E | S N x = rhs x].
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hEq)=> x hx.
  apply/ffunP=> j.
  rewrite giusti_10_3_normal_symbol_coordinates /giusti_10_3_normal_equation_rhs ffunE.
  have hj := hx j.
  rewrite big_ord_recl in hj.
  rewrite big_ord_recl /= -addrA in hj.
  by rewrite -hj addrK.
apply: (@measurable_function_almost_equal R E (extended_real_line R) mu hm _ _ hRI).
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hRight)=> x hx.
exists (((NY (rhs x))^+2)%:E); rewrite !real_total_integrand_graph.
by rewrite hx.
Qed.
End BoundaryNormalSymbolMoment.
