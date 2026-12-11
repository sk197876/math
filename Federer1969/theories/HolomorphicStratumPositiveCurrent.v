(** Federer (1969), 4.2.29, p. 435. The exact positive
    orientation current on a functional stratum component
    is the block used in the descending comparison. The
    frontier nullity makes its boundary vanish on the ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  NormDifferentialUP HolomorphicCoordinateNorm ComplexNormUP
  ComplexEuclideanCoordinates
  FunctionalHolomorphicSubmanifoldUP FunctionalHolomorphicManifold
  FunctionalHolomorphicContainment HolomorphicSubmanifoldRealCoordinates
  AnalyticSubmanifoldUP EuclideanSubmanifoldUP EuclideanSubmanifoldComponents
  ConnectedComponentRelativeClosure ExteriorGrading ExteriorMaps
  ComplexOrientation
  HausdorffMeasure InnerOwnNormTopology MeasureBasic MeasureRestriction
  MeasureAlmostBasic
  CurrentCoefficientNorms CurrentSpaces CurrentSupportGeometry CurrentBoundary
  CurrentBoundarySupport CurrentLocallyFlatBoundary CurrentIntegrationCriterion
  IntegralCurrentClassesUP IntegralCurrentLocalClasses
  CurrentOpenAmbientVariationSealed
  SubmanifoldOrientationUP SubmanifoldOrientationOpenRestriction
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentSealed
  SubmanifoldOrientationBoundary SubmanifoldOrientationCurrentRepresentation
  SubmanifoldOrientationZeroRectifiable SubmanifoldOrientationNormalized
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP
  AnalyticChainLocalSupportNull HolomorphicChainUP
  HolomorphicRegularOrientingField.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicStratumPositiveCurrent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation NC := (@holomorphic_coordinate_norm R n).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation CT := (real_norm_metric_space hNC).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation XI := (inner_metric_space hB).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation pre A := (unpair @^-1` A).
Local Notation p := (m+m)%N.
Local Notation HM k := (@hausdorff_measure R XT k).
Variables W V S : set CX.
Hypothesis hW : forall x, pre W x -> norm_domain_interior NX (pre W) x.
Hypotheses (hVW : V `<=` W) (hS : @is_functional_holomorphic_submanifold R n
  m V S).
Variable a : X.
Hypothesis ha : pre S a.
Local Notation B := (@connected_component XT (pre S) a).
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Local Notation Val k := (real_norm_metric_space (@current_vector_mass_real_norm
  R h2 (n+n) k)).
Local Notation C k := (@current_space R h2 (n+n) (pre W) hW k).
Local Notation spt k := (@current_support R h2 (n+n) (pre W) hW k).
Local Notation Rect k := (@is_locally_rectifiable_current R h2 (n+n) (pre W)
  hW k).
Local Notation Rep k := (@is_integration_representable_current R h2 (n+n) k
  (pre W) hW).
Local Notation Positive x := (@positive_complex_vector R CX p
  (@exterior_power_map R X XR (hom_as_linear unpair) p x)).
Variable E : set X.
Hypotheses (hMass : (HM p (pre S) < +oo)%E)
  (hFront : pre V `&` @closure XT (pre S) `<=` (pre S) `|` E)
  (hNull : @hausdorff_measure R XI p.-1 E = 0%E).

(** Source for [holomorphic_stratum_positive_current]: the
    positive block current of a functional stratum in
    Federer 4.2.29, p. 435, with exact support, variation and
    boundary-free comparison on the original common ball. *)
Theorem holomorphic_stratum_positive_current :
  exists (zeta : BT -> Val p) (Q : C p) (hQ : Rep p Q),
    @is_submanifold_orienting_field R h2 (n+n) p B zeta /\
    (forall b, Positive (zeta b)) /\
    @is_submanifold_orientation_current R h2 (n+n) p (pre W) hW B zeta Q /\
    Rect p Q /\ @is_holomorphic_chain_positive R n h2 W hW V m Q /\
    spt p Q `<=` @closure XT B /\
    @holomorphic_chain_boundary_free R n h2 W hW V p Q /\
    @CurrentOpenAmbientVariation.value R h2 (n+n) p (pre W) hW Q hQ =
      measure_restrict (HM p) B.
Proof.
have hBO : B `<=` pre S := @connected_component_sub XT (pre S) a.
have hSV := @functional_holomorphic_domain_containment R n m V S hS.
have hBW : B `<=` pre W by move=> x hx;
  exact: (@hVW (unpair x) (@hSV (unpair x) (@hBO x hx))).
have hVO := @holomorphic_chain_real_domain_open R n V hS.2.1.
have hVWR : pre V `<=` pre W by move=> x hx; exact: (@hVW (unpair x) hx).
have hMon := functional_holomorphic_submanifold_holomorphic hS.
have hSR := analytic_submanifold_class_one
  (@holomorphic_submanifold_paired_real_coordinates R n m S hMon).
have hSub := @euclidean_submanifold_component R (n+n) p 1%N (pre S) a hSR.
have [eta [hEta [hPos _]]] := @holomorphic_regular_orienting_field R n m h2 S
  hMon.
have [zeta [hField hZPos]] : exists zeta : BT -> Val p,
    @is_submanifold_orienting_field R h2 (n+n) p B zeta /\
    forall b, Positive (zeta b).
  have [O [hO e]] := @euclidean_submanifold_component_relatively_open
    R (n+n) p 1%N (pre S) a hSR.
  rewrite e.
  exists (@submanifold_orientation_restriction R h2 (n+n) p (pre S) O eta).
  split; first exact: (@submanifold_orientation_restriction_laws
    R h2 (n+n) p (pre S) O eta hO hEta).
  by move=> b; exact: hPos (submanifold_orientation_patch_inclusion b).
have hLocalMass (K : set XT) : compact K -> K `<=` pre W ->
    (HM p (B `&` K) < +oo)%E.
  move=> _ _; apply: le_lt_trans _ hMass.
  exact: (@measure_mono R XT _ (@hausdorff_measure_is_measure R XT p)
    (B `&` K) (pre S) (fun x hx => @hBO x hx.1)).
pose Q := @SubmanifoldOrientationCurrent.value R h2 (n+n) p (pre W) hW
  B zeta hBW hSub hLocalMass hField.
have hAction := @SubmanifoldOrientationCurrent.laws R h2 (n+n) p (pre W) hW
  B zeta hBW hSub hLocalMass hField.
have hRect := @submanifold_orientation_current_any_locally_rectifiable
  R h2 (n+n) p (pre W) hW B zeta Q hSub hBW hLocalMass hField hAction.
have hQ := @submanifold_orientation_integration_representable
  R h2 (n+n) p (pre W) hW B zeta hBW hSub hLocalMass hField Q hAction.
have hSup := @submanifold_orientation_current_closure_support R h2 (n+n) p
  (pre W) hW B zeta Q hAction.
have [hMu hDensity] := @submanifold_orientation_current_normalized R h2
  (n+n) p (pre W) hW B zeta Q hAction hBW hSub hLocalMass hField hQ.
have hVBound : @holomorphic_chain_boundary_free R n h2 W hW V p Q.
  have hDegree d : (d <= n)%N -> (0 < d+d)%N -> (0 < (d+d).-1 <= n+n)%N.
    case: d=> [|j] // hj _; apply/andP; split.
    - by rewrite addSn addnS.
    have hAdd := leq_add hj hj.
    rewrite addSn addnS in hAdd *.
    exact: leq_trans (leqnSn (j+j).+1) hAdd.
  have hAux k (z : BT -> Val k) (P : C k) :
      @is_euclidean_submanifold R (n+n) k 1%N B ->
      (forall K : set XT, compact K -> K `<=` pre W ->
        (HM k (B `&` K) < +oo)%E) ->
      @is_submanifold_orienting_field R h2 (n+n) k B z ->
      @is_submanifold_orientation_current R h2 (n+n) k (pre W) hW B z P ->
      Rect k P -> spt k P `<=` @closure XT B ->
      ((0 < k)%N -> (0 < k.-1 <= n+n)%N) ->
      @hausdorff_measure R XI k.-1 E = 0%E ->
      @holomorphic_chain_boundary_free R n h2 W hW V k P.
    case: k z P=> [|k] z P hSub' hMass' hF' hAct' hRect' hSup' hDeg hN;
      first exact I.
    pose D := @current_boundary R h2 (n+n) k (pre W) hW P.
    have hDFlat := @locally_flat_current_boundary R h2 (n+n) k (pre W) hW P
      (locally_integral_flat_current_is_locally_flat
        (locally_rectifiable_current_is_integral_flat hRect')).
    have hDSupp := @submanifold_orientation_current_boundary_support
      R h2 (n+n) k (pre W) hW B z hBW hSub' hMass' hF' P hAct'.
    have hDE : spt k D `&` (pre V) `<=` E.
      move=> x [hxD hxV].
      have hxP := @current_boundary_support_subset R h2 (n+n) k (pre W) hW P
  x hxD.
      have hxBCl := @hSup' x hxP.
      have hxSCl := @closureS XT B (pre S) hBO x hxBCl.
      have [hxS | //] := @hFront x (conj hxV hxSCl).
      exfalso; apply: (hDSupp x hxD).2.
      exact: (@connected_component_relative_closure XT (pre S) a ha x
        (conj hxS hxBCl)).
    have hOutside := @analytic_chain_local_support_hausdorff_null R h2 (n+n) k
      (pre W) hW D (pre V) E (hDeg (ltn0Sn k)) hDFlat hVO hVWR hDE hN.
    by move=> x hx hxD; exact: (hOutside x hxD).2 hx.
  exact: (@hAux p zeta Q hSub hLocalMass hField hAction hRect hSup
    (@hDegree m hS.1) hNull).
exists zeta, Q, hQ; split=> //; split=> //; split=> //; split=> //.
split; last by do 2 (split=> //).
exists hQ.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws
    R h2 (n+n) p (pre W) hW Q hQ)).
apply: (measure_almost_everywhere_mono hm _ hDensity)=> x [b [_ hX]] _.
by rewrite hX; exact: hZPos b.
Qed.
End HolomorphicStratumPositiveCurrent.
