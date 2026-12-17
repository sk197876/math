(** Federer (1969), 4.3.6, p. 443: for the scalar step of the induction,
    a one-sided slice of an integral current is integral almost everywhere.
    The closed sublevel formula of 4.2.1 gives an integral flat
    decomposition at every level, and the normal slicings have finite
    mass together with their boundaries. Apply 4.2.16(2), (3). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentMeasurableRestriction CurrentIntegrationCriterion
  RectifiableCurrentBasic RectifiableCurrentApproximationUP RectifiableCurrentNegate
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentUnionInclusions
  IntegralClosureStatements IntegralClosureUnconditional RectifiableNeighbourhoodRetract
  LipschitzUP LipschitzBasic LipschitzNeighbourhoodRetractUP MetricLocalLipschitzContinuity
  NormalCurrentsUP NormalCurrentBoundary RealMetricBackground CurrentSlicesUP
  CurrentSliceNormal FlatChainsModNuSlice LebesgueScalarMeasure
  MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralScalarBase.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation M d := (@CurrentMass.value R h2 n d Full hFull).
Local Notation bd d := (@current_boundary R h2 n d Full hFull).
Local Notation spt d := (@current_support R h2 n Full hFull d).
Local Notation Rep d :=
  (@is_integration_representable_current R h2 n d Full hFull).
Local Notation Norm d := (@is_normal_current R h2 n Full hFull d).
Variable K : smooth_compact_set hNX Full.
Hypothesis hRet : @is_metric_lipschitz_neighbourhood_retract R XT Full
  (smooth_compact_carrier K).
Local Notation Rect d := (@is_rectifiable_current_supported_in R h2 n d Full hFull K).
Local Notation Int d := (@is_integral_current_supported_in R h2 n Full hFull d K).
Local Notation IFlat d := (@is_integral_flat_current_supported_in R h2 n Full hFull d K).

(** Source for [slice_normal_integral_flat_integral]: the use of
    Federer 4.2.16(2), (3), pp. 413–414, in the scalar step of
    4.3.6, p. 443. Supporting lemma. *)
Local Lemma slice_normal_integral_flat_integral d (T : C d) :
  Norm d T -> IFlat d T -> Int d T.
Proof.
move=> hN hF.
have hM := (@normal_current_is_flat_finite_mass R h2 n d Full hFull T hN).2.
have hR := (@federer_4_2_16_3_unconditional R h2 n d K hRet T).1 (conj hF hM).
clear hF hM.
move: T hN hR; case: d=> [|j] T hN hR; first exact: hR.
apply: (@federer_4_2_16_2_unconditional R h2 n j K hRet T).1.
split; first exact: hR.
have hB := @normal_current_boundary R h2 n Full hFull j T hN.
exact ((@normal_current_is_flat_finite_mass R h2 n j Full hFull (bd j T) hB).2).
Qed.

Variable u : X -> R.
Hypothesis hLip : @is_metric_lipschitz R XT (real_line_metric R) setT u.
Local Notation hu :=
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).
Local Notation lo r := (@current_slice_closed_sublevel R n Full u r).
Local Notation hLo d T hT r :=
  (@current_slice_closed_sublevel_measurable R h2 n Full hFull u hu d T hT r).
Local Notation restrict d T hT r :=
  (@current_measurable_restriction R h2 n d Full hFull T hT (lo r) (hLo d T hT r)).

(** Source for [slice_integral_closed_sublevel]: the closed-sublevel
    restrictions in the scalar step of Federer 4.3.6, p. 443, are
    rectifiable with the same compact index, by 4.1.28 and 4.1.29.
    Supporting lemma. *)
Local Lemma slice_integral_closed_sublevel d (T : C d) (hT : Rep d T) r :
  Rect d T -> Rect d (restrict d T hT r).
Proof.
move=> hRect.
apply: (@rectifiable_neighbourhood_retract_index R h2 n Full hFull K hRet d _).2.
split.
  apply: (@nu_flat_sublevel_rect R h2 n Full hFull u hLip d T hT r).
  by exists K.
move=> x hx.
apply: (@rectifiable_current_support R h2 n d Full hFull K T hRect).
exact: (@current_measurable_restriction_support_subset R h2 n d Full hFull
  T hT (lo r) (hLo d T hT r) x hx).
Qed.

(** Source for [slice_integral_scalar_plus_almost]: the integral-current
    case of the scalar induction in Federer 4.3.6, p. 443. The one-sided
    slice is the one in 4.2.1. The equality with the scalar slice
    of 4.3.1 almost everywhere is supplied by 4.3.4. *)
Theorem slice_integral_scalar_plus_almost j (T : C j.+1) (hI : Int j.+1 T) :
  let hN := (@integral_current_normal_supported R h2 n Full hFull K j.+1 T hI).1 in
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r |
    Int j (@current_slice_plus R h2 n j Full hFull u hu T hN.1.1 hN.1.2 r)].
Proof.
move=> hN.
have hAE := @current_slice_plus_normal_ae R h2 n j Full hFull u hLip T hN.
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _ hAE).
move=> r hr; apply: (slice_normal_integral_flat_integral hr).
pose A := restrict j (bd j T) hN.1.2 r.
pose B := restrict j.+1 T hN.1.1 r.
have hA : Rect j A := @slice_integral_closed_sublevel j (bd j T) hN.1.2 r hI.2.
have hB : Rect j.+1 B := @slice_integral_closed_sublevel j.+1 T hN.1.1 r hI.1.
exists (- A), B; split.
  exact: rectifiable_current_negate hA.
split; first exact: hB.
rewrite (@current_slice_plus_closed_sublevel_form R h2 n j Full hFull
  u hu T hN.1.1 hN.1.2 r).
change (bd j B - A = - A + bd j B).
exact: addrC.
Qed.
End SliceIntegralScalarBase.
