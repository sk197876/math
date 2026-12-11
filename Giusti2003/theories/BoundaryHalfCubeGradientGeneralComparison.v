(** Giusti (2003), Theorem 10.7, p. 357, equation (10.29).
    The flat trace projection allows the arbitrary constant
    comparison in the stated estimate. The affine subtraction
    and gradient decay remain the ones in (10.24) and (10.25). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom HomInnerCoordinates EuclideanStiefelInnerSplitting
  EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  EllipticFiniteTestIntegrals FiniteMeasureBoundedNorm SummableRealArithmetic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality AdmissibleDeformationRectifiableRestriction
  CurrentMapDifferential.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryTangentialDerivativeIteration BoundaryHalfCubeDilation.
From Giusti2003 Require Import BoundaryHalfCubeGradientDecay BoundaryNormalAffineTrace
  BoundaryNormalAffineTests BoundaryTraceSubtraction.
From Giusti2003 Require Import BoundaryHalfCubeGradientOscillation.
From Giusti2003 Require Import BoundaryFlatComparisonScale.
From Federer Require Import MeasurableFunctionUP PartialFunctionBasic.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeGradientGeneralComparison.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation e := (@coordinate_basis R m).
Local Notation coord F i j := (fun x : X => F x (e i) j).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Local Notation sq F := (fun x : X => (NH (F x))^+2).
Variables (A : S_m H R^o 2) (M0 c a : R).
Hypotheses (hMC : 0 < M0) (hc : 0 < c) (ha : 0 < a) (ha1 : a < 1)
  (hA : (symmetric_operator_norm GH.1 NS A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation TD r u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (a^+j*r)) 0%N u F).
Local Notation mass t := (t*(2*t)^+n).

Local Notation MH W F := (is_measure_measurable_function (mu W)
  (partial_function_total (F : E -> inner_metric_space hH))).

Theorem giusti_10_29_half_cube_gradient_general_comparison :
  exists C : R, 0 <= C /\
  forall r t, 0 < r -> 0 < t -> t <= r ->
  forall (u : X -> Y) (F : X -> H) b, TD r u F ->
  forall L : H, MH (Q r) (fun x => F x-L) -> I (Q r) (sq (fun x => F x-L)) b ->
    exists (vmean : 'I_m -> 'I_k -> R) b1,
      (forall i j, I (Q t) (coord F i j) (vmean i j*mass t)) /\
      I (Q t) (fun x => \sum_i \sum_j (coord F i j x-vmean i j)^+2) b1 /\
      b1 <= C*(t/r)^+m.+2*b.
Proof.
have [S [hS hOsc]] := @giusti_10_29_half_cube_gradient_oscillation R n k A M0 c a
  hMC hc ha ha1 hA hRank.
have [K [hK hK0]] := @giusti_10_29_flat_trace_comparison R n k.
exists (S*K); split; first exact: mulr_ge0 hS hK.
move=> r t hr ht htr u F b hData L hM0 hb.
have [d [hd hCap]] := @hK0 r u F L b hr hData.2 hM0 hb.
have [avg [v [hMean [hI hV]]]] := @hOsc r t hr ht htr u F d hData (L (e ord0)) hd.
exists avg,v; split; first exact hMean.
split; first exact hI.
have hp : 0 <= (t/r)^+m.+2 by rewrite exprn_ge0 ?divr_ge0 ?ltW.
apply: le_trans hV _.
have e0 : S*K*(t/r)^+m.+2*b = S*(t/r)^+m.+2*(K*b) by ring.
rewrite e0.
exact: (@ler_wpM2l R (S*(t/r)^+m.+2) (mulr_ge0 hS hp) _ _ hCap).
Qed.
End BoundaryHalfCubeGradientGeneralComparison.
