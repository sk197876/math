(** Giusti (2003), section 10.2, equation (10.25).
    A common compact support and a uniform bound supply the
    integrable majorant for the thin-strip approximation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric FiniteCoordinates
  EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanLebesgueCompactInner
  MeasureUP MeasureRestriction MeasureBasic MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP SummableRealFunctionUP FiniteMeasureBoundedNorm
  RadonMeasureUP BorelRegularMeasureUP TopologicalBorel
  RestrictedTotalLone TotalScalarCutoff
  ExtendedRealOrderTopology ExtendedRealOrderLimit.
From Giusti2003 Require Import BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryThinStripLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCompactErrorLimit.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu := (measure_restrict Leb half).
Local Notation hM := (measure_restrict_is_measure hm half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Theorem giusti_10_25_compactly_dominated_error_limit (K : set E) (B : R) (f : nat -> E -> R) :
  compact K ->
  (forall j, is_measure_measurable_function mu (real_total_integrand (f j))) ->
  (forall j x, K x -> `|f j x| <= B) ->
  (forall j x, ~ K x -> f j x=0) ->
  (forall x, half x -> exists J : nat, forall j, (J<=j)%N -> f j x=0) ->
  exists a : nat -> R, (forall j, I (f j) (a j)) /\ extended_order_limit (fun j => (a j)%:E) 0.
Proof.
move=> hK hF hB hOff hZero.
have hKL : measure_measurable Leb K.
  exact: (@borel_regular_borel_measurable R E Leb hm (@euclidean_lebesgue_borel_regular R m) K
    (closed_borel_set (compact_closed (@metric_hausdorff R E) hK))).
have hKM := @measure_restrict_measurable R E Leb half K hKL.
have hFin : (mu K < +oo)%E.
  apply: le_lt_trans (@measure_mono R E Leb hm (half `&` K) K (fun x hx => hx.2)) _.
  exact: (@radon_compact_finite R E Leb (@euclidean_lebesgue_radon R m) K hK).
have h0 := @measure_nonnegative R E mu hM K.
have hKFin : mu K \is a fin_num by rewrite (ge0_fin_numE h0).
pose mass := fine (mu K).
have eMass : (measure_restrict mu K) setT = mass%:E by rewrite /measure_restrict setIT /mass fineK.
pose g := total_scalar_cutoff K (fun _ => B).
have hConst := @finite_measure_constant_integral R E (measure_restrict mu K)
  (measure_restrict_is_measure hM K) mass B eMass.
have hC : is_measure_integral (measure_restrict mu K) (real_total_integrand (fun _ => B)) (B*mass)%:E.
  by apply: (measure_integral_graph_equivalent _ hConst)=> x z; rewrite real_total_integrand_graph.
have hg : I g (B*mass) :=
  (@restricted_real_integral_cutoff_iff R E mu hM K (fun _ => B) _ hKM).1 hC.
apply: (@giusti_10_25_bounded_eventually_vanishing_moments R E mu hM f g _ hF).
- by exists (B*mass).
- move=> j x; case: (pselect (K x))=> hx.
  + by rewrite /g total_scalar_cutoff_on //; exact: hB.
  by rewrite /g total_scalar_cutoff_off // hOff // normr0.
exact: (@measure_almost_everywhere_mono R E mu hM half _ hZero
  (@measure_restrict_almost_everywhere_set R E Leb hm half)).
Qed.
End BoundaryCompactErrorLimit.
