(** Menne (2012), Lemmas 7.6 and 7.8, pp. 41–42.
    Bounded coordinate derivatives allow the quadratic
    Dirichlet solution to be approximated in the first-order
    Sobolev norm at the exponent used for the adjoint solution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom FiniteCoordinates NormDifferentialUP NormOpenDomainLaws
  CurrentMapDifferential EllipticSystemForms MeasureUP MeasureRestriction MeasureIntegralUP
  MeasurableFunctionUP SummableRealFunctionUP PartialFunctionBasic ClassOneWeakHarmonic MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality MeasureLpAlmostEquality ExtendedRealOrderLimit TotalScalarCutoff
  EllipticInwardBalls CoveringFamilyUP.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevTraceGradientApproximation
  MollificationLpRestriction PotentialMorreyMollification PotentialMorreyWeakMixedBall.
From Giusti2003 Require Import BoundaryZeroExtendedField.
From Giusti2003 Require Import DirichletScalarZeroExtension DirichletCoordinateTrace.
From Menne2012 Require Import AdjointCoordinateGradient AdjointDirichletExtension AdjointLpApproximation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointBallZeroTrace.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation d S f := (@current_map_differential R m k S f).
Variables (a : E) (r p : R).
Local Notation U := [set x : E | NX (x-a)<r].
Local Notation hU := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu := (measure_restrict Leb U).
Local Notation hM := (measure_restrict_is_measure hm U).
Local Notation cut f := (giusti_10_1_zero_field U f).
Local Notation I gamma f b := (is_measure_integral gamma (real_total_integrand f) b%:E).
Local Notation M gamma T f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).
Local Notation MY f q := (M mu YT f /\ I mu (fun x => (NY (f x))^+2) q).
Local Notation MH f q := (M mu HT f /\ I mu (fun x => (NH (f x))^+2) q).
Local Notation L gamma := (total_scalar_lp gamma p%:E).
Local Notation N gamma := (finite_total_scalar_lp_norm gamma p%:E).
Local Notation wd i f g := (@has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i) f g).
Local Notation Lim z := (extended_order_limit (fun i => (z i)%:E) 0).

Theorem menne_7_6_ball_dirichlet_coordinate_zero_trace
    (u : X -> Y) (F : X -> H) (W : 'I_m -> 'I_m -> 'I_k -> X -> R)
    (theta : nat -> X -> Y) b c (b_j c_j : nat -> R) :
  0 < r -> m%:R < p -> MY u b -> MH F c ->
  (forall j, L mu (fun x => u x j)) ->
  (forall i j, wd i (fun x => u x j) (fun x => F x (e i) j) /\ L mu (fun x => F x (e i) j)) ->
  (forall i l j, wd i (fun x => F x (e l) j) (W i l j) /\ L mu (W i l j)) ->
  (forall j, is_elliptic_system_test U (theta j)) ->
  (forall j, MY (fun x => theta j x-u x) (b_j j)) ->
  (forall j, MH (fun x => d U (theta j) x-F x) (c_j j)) ->
  Lim b_j -> Lim c_j ->
  forall j, @in_zero_trace_sobolev_space R m U hU 1%N p (fun x => u x j).
Proof.
move=> hr hp hu hF hUL hFL hWL ht hb hc hBl hCl.
have hp1 : 1 < p by apply: le_lt_trans _ hp; rewrite ler1n.
have hUM := @gt_ball_lebesgue_measurable R m a r.
pose mass := (@euclidean_unit_ball_volume R m)*r^+m.
have hVal := (euclidean_unit_ball_volumeE R m).2.
have hm0 : 0 <= mass := mulr_ge0 (ltW hVal) (exprn_ge0 _ (ltW hr)).
have eU : U=metric_open_ball a r.
  apply/seteqP; split=> x; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have hMass : mu setT=mass%:E by rewrite eU /measure_restrict setIT elliptic_open_ball_measure //.
have hValue j : exists K, measure_almost_everywhere mu [set x | `|u x j| <= K].
  have [hK _] := @gt_7_26_weak_ball_mixed_essential_value_bound R m a p r p
    (fun x => u x j) (fun i x => F x (e i) j) (ltn0Sn n) hp hp1 hr (hUL j)
    (fun i => conj (hFL i j).2 (hFL i j).1).
  by eexists; exact: hK.
have hGrad i j : exists K, measure_almost_everywhere mu [set x | `|F x (e i) j| <= K].
  have [hK _] := @gt_7_26_weak_ball_mixed_essential_value_bound R m a p r p
    (fun x => F x (e i) j) (fun l => W l i j) (ltn0Sn n) hp hp1 hr (hFL i j).2
    (fun l => conj (hWL l i j).2 (hWL l i j).1).
  by eexists; exact: hK.
have [V [hV0 hV]] := @menne_7_8_dirichlet_extension_essential_norm R E Leb hm U
  Y _ hY [the finType of 'I_k] u (fun j x => u x j)
  ltac:(move=> x; rewrite inner_norm_sqr /euclidean_inner_product; apply: eq_bigr=> j _; by rewrite expr2)
  hValue.
have [C [hC0 hC]] := @menne_7_8_dirichlet_extension_essential_norm R E Leb hm U
  H _ hH [the finType of ('I_m * 'I_k)%type] F (fun ij x => F x (e ij.1) ij.2)
  ltac:(by move=> x; rewrite elliptic_hom_norm_square pair_bigA)
  (fun ij => hGrad ij.1 ij.2).
have [hu0 [b0 hb0]] := @menne_7_8_dirichlet_extension_summable_norm R E Leb hm U hUM
  Y _ hY u b mass hm0 hMass hu.1 hu.2.
have [hF0 [c0 hc0]] := @menne_7_8_dirichlet_extension_summable_norm R E Leb hm U hUM
  H _ hH F c mass hm0 hMass hF.1 hF.2.
have eu j : (fun x => cut u x j) = total_scalar_cutoff U (fun x => u x j).
  apply: funext=> x; case: (pselect (U x))=> hx.
  - by rewrite giusti_10_1_zero_field_on // total_scalar_cutoff_on.
  by rewrite giusti_10_1_zero_field_off // total_scalar_cutoff_off // ffunE.
have eF i j : (fun x => cut F x (e i) j) = total_scalar_cutoff U (fun x => F x (e i) j).
  apply: funext=> x; case: (pselect (U x))=> hx.
  - by rewrite giusti_10_1_zero_field_on // total_scalar_cutoff_on.
  by rewrite giusti_10_1_zero_field_off // total_scalar_cutoff_off // hom_zeroE ffunE.
have hWeak := @menne_7_8_weak_gradient_from_coordinates R m k (cut u) (cut F) ltac:(
  move=> i j; rewrite eu eF;
  exact: (@giusti_10_63_dirichlet_zero_extended_coordinate_gradient R m k U hUM mass hm0 hMass
    u F theta b c b_j c_j i j hu.1 hu.2 hF.1 hF.2 ht hb hc hBl hCl)).
have hOff x : r < NX (x-a) -> cut u x=0.
  move=> hx; apply: giusti_10_1_zero_field_off=> h.
  by move: (lt_trans hx h); rewrite ltxx.
apply: (@giusti_10_63_coordinate_zero_trace_from_vector_tests R m k U hU hUM p mass hp1 hm0 hMass u F hUL hFL).
move=> eps he.
have [phi [hPhi [hValErr [hGradErr _]]]] := @menne_7_8_bounded_gradient_lp_approximants R n k a r p hp1
  (cut u) (cut F) b0 c0 V C hr hV0 hC0 hOff hu0 hF0 hb0 hc0 hWeak hV hC eps he.
have hRestr g g' : (forall x, U x -> g x=g' x) ->
    L Leb g /\ N Leb g < eps -> L mu g' /\ N mu g' < eps.
  move=> hAgree [hL hN].
  have [hL0 hN0] := @gt_7_2_restriction_lp_bound R E Leb hm p (ltW hp1) U hUM g hL.
  have hEq : measure_almost_everywhere mu [set x | g x=g' x].
    apply: (@measure_almost_everywhere_mono R E mu hM U _ _
      (@measure_restrict_almost_everywhere_set R E Leb hm U))=> x hx.
    exact: hAgree.
  have hEqG : measure_almost_equal mu (total_scalar_function g) (total_scalar_function g').
    apply: (@measure_almost_everywhere_mono R E mu hM _ _ _ hEq)=> x hx.
    by exists (g x); split=> //; rewrite hx.
  have hL1 : L mu g'.
    apply: (@total_scalar_lp_finite_equivalence R E mu hM p g').2.
    exact: (@measure_lp_function_almost_equal R E R^o (fun v => `|v|)
      (@scalar_absolute_value_norm R) mu hM p _ _ ((@total_scalar_lp_finite_equivalence R E mu hM p g).1 hL0) hEqG).
  have eN := @total_scalar_lp_norm_almost_equal R E mu hM p%:E g g' hL0 hL1 hEq.
  by split=> //; rewrite /finite_total_scalar_lp_norm -eN; exact: le_lt_trans hN0 hN.
exists phi; split=> //; split.
- move=> j; apply: (hRestr _ _ _ (hValErr j))=> x hx.
  by rewrite giusti_10_1_zero_field_on.
move=> i j; apply: (hRestr _ _ _ (hGradErr i j))=> x hx.
by rewrite giusti_10_1_zero_field_on.
Qed.
End AdjointBallZeroTrace.
