(** Giusti (2003), section 10.2, p. 357. The homothety of
    the last paragraph before Theorem 10.7 takes the radius-r
    half-cube to the unit half-cube with its Lebesgue density. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanDilationPushforward MeasureUP MeasureRestriction MeasurePushforward
  MeasureScaleIntegral MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  RadonWeightedPushforwardIntegral PushforwardMeasurabilityTransfer PartialFunctionUP MeasurableGraphEquivalence
  ExtendedRealOrderTopology.
From Giusti2003 Require Import BoundaryHalfCube.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeDilation.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation dilate := (fun x : E => (r^-1*:x : E)).

Lemma giusti_10_7_inverse_dilation_half_cube s : dilate @^-1` (Q s) = Q (r*s).
Proof.
have hri : 0 < r^-1 by rewrite invr_gt0.
apply/seteqP; split=> x hx i.
- have hi := hx i; rewrite !ffunE in hi.
  have /andP[hl hu] := hi.
  apply/andP; split.
  + case: (i == ord0) in hl *.
    * have h : 0 < r*(r^-1*x i) by rewrite mulr_gt0.
      by rewrite mulrA mulfV ?gt_eqF // mul1r in h.
    have h : r*(-s) < r*(r^-1*x i) by rewrite (ltr_pM2l hr).
    by rewrite mulrN mulrA mulfV ?gt_eqF // mul1r in h.
  have h : r*(r^-1*x i) < r*s by rewrite (ltr_pM2l hr).
  by rewrite mulrA mulfV ?gt_eqF // mul1r in h.
have /andP[hl hu] := hx i.
rewrite !ffunE; apply/andP; split.
- case: (i == ord0) in hl *; first exact: mulr_gt0 hri hl.
  have h : r^-1*(-(r*s)) < r^-1*x i by rewrite (ltr_pM2l hri).
  by rewrite mulrN mulrA mulVf ?gt_eqF // mul1r in h.
have h : r^-1*x i < r^-1*(r*s) by rewrite (ltr_pM2l hri).
by rewrite mulrA mulVf ?gt_eqF // mul1r in h.
Qed.

Theorem giusti_10_7_half_cube_dilation_measure s :
  measure_pushforward dilate (measure_restrict Leb (Q (r*s))) =
  measure_scale (r^+m) (measure_restrict Leb (Q s)).
Proof.
apply: funext=> U.
have e : Q (r*s) `&` (dilate @^-1` U) = dilate @^-1` (Q s `&` U).
  by rewrite -giusti_10_7_inverse_dilation_half_cube.
rewrite /measure_pushforward /measure_restrict e.
have h := congr1 (fun mu => mu (Q s `&` U)) (@euclidean_inverse_dilation_pushforward R m r hr).
exact: h.
Qed.

Theorem giusti_10_7_half_cube_dilation_integral s (f : E -> R) b :
  is_measure_integral (measure_restrict Leb (Q s)) (real_total_integrand f) b%:E ->
  is_measure_integral (measure_restrict Leb (Q (r*s)))
    (real_total_integrand (fun x => f (dilate x))) ((r^+m)*b)%:E.
Proof.
move=> hF.
pose nu := measure_restrict Leb (Q s).
pose mu := measure_restrict Leb (Q (r*s)).
have hN := measure_restrict_is_measure hLeb (Q s).
have hm := measure_restrict_is_measure hLeb (Q (r*s)).
have hR : 0 < r^+m by rewrite exprn_gt0.
have hPush : is_measure_integral (measure_pushforward dilate mu) (real_total_integrand f) ((r^+m)*b)%:E.
  rewrite /mu giusti_10_7_half_cube_dilation_measure.
  by move: (@measure_scale_integral R E nu hN (r^+m) hR _ b%:E hF); rewrite -EFinM.
have hCancel : cancel dilate (fun x : E => (r*:x : E)).
  by move=> x; rewrite scalerA mulfV ?gt_eqF // scale1r.
have hInj := can_inj hCancel.
have hg := @measurable_function_pushforward_precompose R E E (extended_real_line R)
  dilate mu (real_total_integrand f) hInj hPush.1.
have hComp : is_measure_measurable_function mu (real_total_integrand (fun x => f (dilate x))).
  apply: (@measurable_function_graph_equivalent R E (extended_real_line R) mu _ _ _ hg)=> x z.
  change (partial_function_graph (real_total_integrand f) (dilate x) z <->
    partial_function_graph (real_total_integrand (fun y => f (dilate y))) x z).
  by rewrite !real_total_integrand_graph.
exact: (@real_total_pushforward_integral_iff R E E mu hm dilate f hComp _).2 hPush.
Qed.
End BoundaryHalfCubeDilation.
