(** Gilbarg and Trudinger (2001), Lemma 7.14, p. 161.
    Finiteness of the two kernels used in the smooth-test proof. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormClassOneUP EuclideanLebesgueDimensions
  EuclideanLebesgueBoxes EuclideanSphereMeasurable EuclideanBallVolume
  LebesgueScalarMeasure RealMetricBackground MeasureFiniteClosure HausdorffMeasure HausdorffUnitSphereMass TaggedStepMeasurability
  MeasureUP MeasureBasic MeasureSplit MeasureRestriction RestrictedAlmostEverywhere
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasurableFunctionUP
  MeasureAbsoluteSummability PartialAbsolutePartsGraph PartialExtendedArithmetic PartialExtendedOrderLoci
  ExtendedRealOrderTopology MeasureSubsetIntegral RestrictedIntegralIdentity PartialFunctionUP MeasureIntegralGraphEquivalence
  FiniteMeasureBoundedNorm SummableRealFunctionUP
  ProductMeasure ProductRectangleValue InvariantProbabilityOrbitIntegral.
From GT2001 Require Import PotentialIntegral PotentialRepresentation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma gt_finite_real_integral_of_bound (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (f : X -> R) (a M : R) :
  mu setT = a%:E ->
  is_measure_measurable_function mu (real_total_integrand f) ->
  measure_almost_everywhere mu [set x | (`|f x| <= M)%R] ->
  exists b : R, is_measure_integral mu (real_total_integrand f) b%:E.
Proof.
move=> hMass hMeas hBound.
have hConst := @finite_measure_constant_integral R X mu hm a M hMass.
pose H := real_total_integrand (fun _ : X => M).
have hDom : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand f)) H).
  apply: (measure_almost_everywhere_mono hm _ hBound)=> x hx.
  exists (`|f x|)%:E, M%:E; split.
  - exists (f x)%:E; split; first by apply/real_total_integrand_graph.
    by rewrite abse_EFin.
  by split; [apply/real_total_integrand_graph | rewrite lee_fin].
have hConst' : is_measure_summable mu H.
  exists (M*a).
  apply: (measure_integral_graph_equivalent _ hConst)=> x z.
  by rewrite /H real_total_integrand_graph; split.
exact ((@measure_dominated_summable R X mu hm _ H hMeas hConst' hDom).1).
Qed.

Section FubiniBounds.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation S := ([set w : T | N w = 1]).
Local Notation H := (@hausdorff_measure R T (n-1)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).

Variables (u : X -> R) (Du : X -> Hom X R^o) (x : X) (L M : R).
Local Notation I := ([set t : R | (0 < t <= L)%R]).
Local Notation hL1 := (@lebesgue_scalar_is_measure R).
Local Notation hH := (@hausdorff_measure_is_measure R T (n-1)).
Local Notation mu := (measure_restrict L1 I).
Local Notation sigma := (measure_restrict H S).
Local Notation hm := (measure_restrict_is_measure hL1 I).
Local Notation hs := (measure_restrict_is_measure hH S).
Local Notation pair := (product_measure hm hs).
Local Notation hp := (product_measure_is_measure hm hs).
Local Notation radial t w := (Du (x+t*:w) (-w)).
Local Notation join := (real_total_integrand (fun t : R * T => radial t.1 t.2)).
Local Notation kernel := (fun z : T => Du (x+z) (-z) / (N z)^+n).

(** In the smooth-test case the kernel singularity is integrable
    by (7.32). The radial integrands are bounded on a finite
    rectangle after cancellation of the Jacobian. *)
Theorem gt_7_14_potential_formula_of_measurability :
  (0 < n)%N -> 0 < L ->
  is_norm_class_one_field N (fun z : R^o => `|z|) setT u Du ->
  (forall w, S w -> u (x+L*:w) = 0) ->
  0 <= M ->
  (forall z v, N z <= L -> `|Du (x+z) v| <= M * N v) ->
  (forall y, L < N y -> Du (x+y) = 0) ->
  is_measure_measurable_function Leb (real_total_integrand kernel) ->
  (forall t, I t -> is_measure_measurable_function sigma
    (real_total_integrand (fun w : T => radial t w))) ->
  is_measure_measurable_function pair join ->
  is_measure_integral Leb (real_total_integrand kernel)
    ((n%:R * euclidean_unit_ball_volume R n) * u x)%R%:E.
Proof.
move=> hn hL hu hEnd hM hDu hOff hKernel hAngular hJoint.
have hSI : measure_measurable H S := @euclidean_norm_sphere_hausdorff_measurable R n (n-1) 1.
have hI : measure_measurable L1 I.
  apply: lebesgue_scalar_borel_measurable.
  have e : I = [set t : R | t \in `]0,L]].
    by apply/seteqP; split=> t; rewrite /mkset in_itv.
  by rewrite e; exact: (@right_closed_interval_borel R 0 L).
have hN1 : (-1 : R) < 0 by rewrite ltrN10.
have hFin : (mu setT < +oo)%E.
  rewrite /measure_restrict setIT.
  apply: le_lt_trans (@measure_mono R R L1 hL1 I (`]-1,L+1[) _) _.
    move=> t /andP [ht0 htL]; rewrite /mkset in_itv /=.
    apply/andP; split.
    - exact: lt_trans hN1 ht0.
    - by apply: le_lt_trans htL _; rewrite ltrDl.
  have hUpper : (0 : R) <= L + 1 := addr_ge0 (ltW hL) ler01.
  have hEndpoints : (-1 : R) <= L + 1 := le_trans (ltW hN1) hUpper.
  by rewrite (@lebesgue_scalar_open_interval R (-1) (L+1) hEndpoints) ltry.
pose a := fine (mu setT).
pose b := n%:R * euclidean_unit_ball_volume R n.
have hFin' : mu setT \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative hm setT)).
have ha : mu setT = a%:E := esym (fineK hFin').
have hb : sigma setT = b%:E.
  by rewrite /measure_restrict setIT; exact: hausdorff_unit_sphere_mass.
have hPmass : pair setT = (a*b)%:E.
  have e : (setT : set (R * T)) = setT `*` setT by apply/seteqP; split=> p //; by split.
  by rewrite e (@product_measure_rectangle_value R R T mu sigma hm hs
    setT setT (measure_measurable_whole hm) (measure_measurable_whole hs)) ha hb -EFinM.
have hBound t w : I t -> S w -> `|radial t w| <= M.
  move=> /andP [ht htl] hw.
  have hv : N (t*:w) <= L by rewrite inner_normZ (ger0_norm (ltW ht)) hw mulr1.
  by move: (hDu (t*:w) (-w) hv); rewrite inner_normN hw mulr1.
have hAngularInt t : I t -> exists c : R, is_measure_subset_integral H S
    (real_total_integrand (fun w : T => radial t w)) c%:E.
  move=> ht.
  have hB : measure_almost_everywhere sigma [set w | `|radial t w| <= M].
    apply/(restricted_almost_everywhere_iff H S).
    apply: (measure_almost_everywhere_mono hH _ (measure_almost_everywhere_true hH)).
    by move=> w _ hw; exact: hBound.
  have [c hc] := @gt_finite_real_integral_of_bound R T sigma hs
    (fun w : T => radial t w) b M hb (hAngular t ht) hB.
  exists c.
  exact: ((@restricted_integral_zero_extension_iff R T H hH S _ _ hSI).1 hc).
have hIO : mu (~` I) = 0%E by rewrite /measure_restrict setICr (measure_empty hL1).
have hSO : sigma (~` S) = 0%E by rewrite /measure_restrict setICr (measure_empty hH).
have hIC := @measure_null_measurable R R mu hm (~` I) hIO.
have hSC := @measure_null_measurable R T sigma hs (~` S) hSO.
have hLNull : pair ((~` I) `*` setT) = 0%E.
  by rewrite (@product_measure_rectangle_value R R T mu sigma hm hs
    (~` I) setT hIC (measure_measurable_whole hs)) hIO mul0e.
have hRNull : pair (setT `*` (~` S)) = 0%E.
  by rewrite (@product_measure_rectangle_value R R T mu sigma hm hs
    setT (~` S) (measure_measurable_whole hm) hSC) hSO mule0.
have hRect : measure_almost_everywhere pair (I `*` S).
  apply: (@measure_null_subset R _ pair hp (~` (I `*` S))
    (((~` I) `*` setT) `|` (setT `*` (~` S)))).
  - move=> [t w] hNot.
    case: (pselect (I t))=> ht; last by left; split.
    right; split=> // hw; apply: hNot.
    by split.
  - exact: (@measure_null_union R (R*T)%type pair hp
      ((~` I) `*` setT) (setT `*` (~` S)) hLNull hRNull).
have hJointBound : measure_almost_everywhere pair [set z : R*T | `|radial z.1 z.2| <= M].
  apply: (measure_almost_everywhere_mono hp _ hRect).
  by move=> [t w] [ht hw]; exact: hBound.
have [v hv] := @gt_finite_real_integral_of_bound R (R*T)%type pair hp
  (fun t => radial t.1 t.2) (a*b) M hPmass hJoint hJointBound.
have hCount := @finite_measure_function_countably_measurable R (R*T)%type pair hp join.
have hPFin : (pair setT < +oo)%E by rewrite hPmass ltry.
have hCount' := hCount hPFin hJoint.
have [d [hd _]] := @gt_7_14_potential_integrable R n Du x L M hn hL hM hDu hOff hKernel.
exact: (@gt_7_14_smooth_potential_formula R n u Du x L hn hL hu hEnd hOff hSI hI
  (ex_intro _ (d%:E) hd) hAngularInt (ex_intro _ (v%:E) hv) hCount').
Qed.
End FubiniBounds.
