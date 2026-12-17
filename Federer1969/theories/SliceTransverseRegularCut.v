(** Federer (1969), 4.3.11, p. 449: choose integral cuts
    of the original current well away from a prescribed
    weight level. The boundary of a regular cut has the
    old restricted boundary plus the one-sided slice,
    as in 4.2.1, p. 395, and 4.3.6, p. 443. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentSupportLinearUnion
  CurrentMeasurableRestriction CurrentIntegrationCriterion CurrentSlicesUP
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentUnionInclusions
  RectifiableCurrentBasic RectifiableCurrentApproximationUP RectifiableCurrentAlgebra
  RectifiableNeighbourhoodRetract LipschitzUP LipschitzBasic LipschitzNeighbourhoodRetractUP
  MetricLocalLipschitzContinuity FlatChainsModNuSlice SliceIntegralScalarBase
  RealMetricBackground LebesgueScalarMeasure MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RegularCut.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation U := (fun _ : X=>True).
Local Notation hU := (fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation C q := (@current_space R h2 N U hU q).
Local Notation Rep q := (@is_integration_representable_current R h2 N q U hU).
Local Notation spt q := (@current_support R h2 N U hU q).
Local Notation bd := (@current_boundary R h2 N j U hU).
Variable K : smooth_compact_set hNX U.
Hypothesis hK : @is_metric_lipschitz_neighbourhood_retract R XT U (smooth_compact_carrier K).
Local Notation Int q := (@is_integral_current_supported_in R h2 N U hU q K).
Local Notation Rect q := (@is_rectifiable_current_supported_in R h2 N q U hU K).
Variable u : X->R.
Hypothesis hLip : @is_metric_lipschitz R XT (real_line_metric R) U u.
Local Notation hu := (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).
Local Notation Cut q T hT r := (@current_measurable_restriction R h2 N q U hU T hT
  (@current_slice_closed_sublevel R N U u r)
  (@current_slice_closed_sublevel_measurable R h2 N U hU u hu q T hT r)).
Variable (T : C m) (hT : Int m T).
Let hN := (@integral_current_normal_supported R h2 N U hU K m T hT).1.
Local Notation hRep := hN.1.1.
Local Notation hBRep := hN.1.2.
Local Notation S r := (@current_slice_plus R h2 N j U hU u hu T hRep hBRep r).
Local Notation Tlo r := (Cut m T hRep r).
Local Notation Blo r := (Cut j (bd T) hBRep r).

(** Source for [slice_transverse_regular_cut]: the integral
    cuts used for the integer-valued weight case of Federer
    4.3.11, p. 449, with the original level support from
    4.2.1, p. 395. *)
Theorem slice_transverse_regular_cut :
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r | Int m (Tlo r)] /\
  forall r, spt j (bd (Tlo r)) `<=` spt j (bd T) `|`
    ([set x | u x=r] `&` spt m T).
Proof.
have hRect q (P : C q) (hP : Rep q P) r : Rect q P -> Rect q (Cut q P hP r).
  move=> hP0.
  apply: (@rectifiable_neighbourhood_retract_index R h2 N U hU K hK q _).2.
  split.
  - apply: (@nu_flat_sublevel_rect R h2 N U hU u hLip q P hP r).
    by exists K.
  move=> x hx; apply: (@rectifiable_current_support R h2 N q U hU K P hP0).
  exact: (@current_measurable_restriction_support_subset R h2 N q U hU P hP
    (@current_slice_closed_sublevel R N U u r)
    (@current_slice_closed_sublevel_measurable R h2 N U hU u hu q P hP r) x hx).
have eBoundary r : bd (Tlo r)=S r+Blo r.
  have e := @current_slice_plus_closed_sublevel_form R h2 N j U hU u hu T hRep hBRep r.
  by rewrite e subrK.
split.
- have hSlice := @slice_integral_scalar_plus_almost R h2 N K hK u hLip j T hT.
  apply: (@measure_almost_everywhere_mono R (real_line_metric R)
    (@lebesgue_scalar_measure R) (lebesgue_scalar_is_measure R) _ _ _ hSlice)=> r hr.
  split; first exact: (@hRect m T hRep r hT.1).
  rewrite eBoundary.
  exact: (@rectifiable_current_add R h2 N j U hU K (S r) (Blo r)
    (@integral_current_is_rectifiable_supported R h2 N U hU K j (S r) hr)
    (@hRect j (bd T) hBRep r hT.2)).
move=> r x hx.
have hx0 : spt j ((1:R)*:S r+Blo r) x by rewrite scale1r -eBoundary.
have [hSlice|hCut] := @current_support_linear_union R h2 N j U hU 1 (S r) (Blo r) x hx0.
- right; exact: (@current_slice_plus_support_subset R h2 N j U hU u hu T hRep hBRep r x hSlice).
left.
exact: (@current_measurable_restriction_support_subset R h2 N j U hU (bd T) hBRep
  (@current_slice_closed_sublevel R N U u r)
  (@current_slice_closed_sublevel_measurable R h2 N U hU u hu j (bd T) hBRep r) x hCut).
Qed.
End RegularCut.
