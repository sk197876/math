(** Federer (1969), 4.2.28, p. 434. The original measurable
    ball cuts in the compact block generation are linear.
    Apply the common smooth approximants of 4.2.1 to any
    open superlevel of a continuous scalar function. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  RealMetricBackground
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothFunctionSpaceUP SmoothFunctionSpaceLaws
  CurrentDomain CurrentSpaces CurrentEvaluation
  CurrentPointEvaluation CurrentIntegrationCriterion CurrentContraction
  CurrentSlicesUP CurrentSliceCutoff CurrentMeasurableRestriction
  NormalisedCurrentSealed MeasureUP RealFiniteOrderLimitSum
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticSuperlevelCutLinear.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Variable u : X -> R.
Hypothesis hCont : continuous (u : XT -> real_line_metric R).
Variable r : R.
Local Notation CT := (@current_space R h2 n W hW m).
Local Notation Rep := (@is_integration_representable_current R h2 n m W hW).
Local Notation action := (@current_value R h2 n W hW m).
Local Notation A := (@current_slice_strict_superlevel R n W u r).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 n m W hW T hT).
Local Notation cut T hT hA :=
  (@current_measurable_restriction R h2 n m W hW T hT A hA).
Local Notation contract g := (@current_contraction R h2 n 0%N m W hW g).

(** Source for [analytic_chain_superlevel_cut_linear]: the
    measurable cuts of the block sums in Federer 4.2.28,
    p. 434 are linear by the smooth approximation of the same
    superlevel characteristic for each original current. *)
Theorem analytic_chain_superlevel_cut_linear c (T S : CT)
    (hT : Rep T) (hS : Rep S) (hP : Rep (c*:T+S))
    (hA : measure_measurable (mu T hT) A)
    (hB : measure_measurable (mu S hS) A)
    (hC : measure_measurable (mu (c*:T+S) hP) A) :
  cut (c*:T+S) hP hC = c *: cut T hT hA + cut S hS hB.
Proof.
have [f [hSmooth [hBounds [_ hPoint]]]] :=
  @current_slice_superlevel_approximants_exists R n W hW u hCont r.
have [gT [hgT hLimT]] := @current_slice_smooth_coefficient_restriction_limit
  R h2 n m W hW T hT A hA f hSmooth hBounds hPoint.
have [gS [hgS hLimS]] := @current_slice_smooth_coefficient_restriction_limit
  R h2 n m W hW S hS A hB f hSmooth hBounds hPoint.
have [gP [hgP hLimP]] := @current_slice_smooth_coefficient_restriction_limit
  R h2 n m W hW (c*:T+S) hP A hC f hSmooth hBounds hPoint.
have eS : gS = gT.
  apply: funext=> j.
  apply: (smooth_function_extensional
    (@current_smooth_space_laws R h2 n W hW 0%N)).
  by move=> x hx; rewrite (hgS j x hx) (hgT j x hx).
have eP : gP = gT.
  apply: funext=> j.
  apply: (smooth_function_extensional
    (@current_smooth_space_laws R h2 n W hW 0%N)).
  by move=> x hx; rewrite (hgP j x hx) (hgT j x hx).
rewrite eS in hLimS; rewrite eP in hLimP.
apply: (@current_values_extensional R h2 n m W hW) => phi.
have hLin := @real_finite_order_limit_linear R
  (fun j => action (contract (gT j) T) phi)
  (fun j => action (contract (gT j) S) phi)
  (action (cut T hT hA) phi) (action (cut S hS hB) phi)
  c (hLimT phi) (hLimS phi).
have hEq j : action (contract (gT j) (c*:T+S)) phi =
    c * action (contract (gT j) T) phi + action (contract (gT j) S) phi.
  rewrite (linearP (contract (gT j))).
  exact: (linearP (@current_point_evaluation R h2 n m W hW phi)).
have hSeq : (fun j => (action (contract (gT j) (c*:T+S)) phi)%:E) =
    (fun j => (c*action (contract (gT j) T) phi +
      action (contract (gT j) S) phi)%:E).
  by apply: funext=> j; rewrite hEq.
have hSum := hLimP phi.
rewrite hSeq in hSum.
rewrite (EFin_inj (extended_order_limit_unique hSum hLin)).
exact: esym (linearP (@current_point_evaluation R h2 n m W hW phi)
  c (cut T hT hA) (cut S hS hB)).
Qed.
End AnalyticSuperlevelCutLinear.
