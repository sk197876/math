(** Federer (1969), 4.5.6, pp. 478–479. At an original planar
    tangent of a characteristic boundary, characteristic compactness
    forces density one and supplies the exterior normal of 4.5.5. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormLinearDomainLaws
  NormBoundedLinearTopology InnerNorm InnerMetric HilbertFormCompactness
  NormConvexConnected ExteriorGrading ExteriorNorm SimpleElementary
  AssociatedSubspace ModuleQuotient PartialFunctionUP
  MetricClosedBalls MetricDensities MeasureUP MeasureRestriction
  HausdorffMeasure
  CurrentSpaces CurrentBoundary CurrentDilation EuclideanAdditiveGroup
  CurrentAmbientVariation CurrentDensityAction
  EuclideanLebesgueDimensions EuclideanCharacteristicCurrent NormalCurrentsUP
  BoundaryRectifiabilityBallSlice CurrentTangentRescaling
  CurrentTangentLocalFlat
  CurrentTangentWeakLimit GaussGreenExteriorNormal
  GaussGreenCharacteristicBlowup
  GaussGreenTangentHalfspaceModel GaussGreenBlowupModelJump
  GaussGreenPhaseLimitNormal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenTangentPointNormal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := (j.+1).
Local Notation X := (R_n R n).
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hInner).
Local Notation hNX := (inner_norm_real_norm hInner).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space hInner).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) => @norm_full_domain_interior R X
  NX x).
Local Notation C m := (@current_space R h2 n F hF m).
Local Notation bd := (@current_boundary R h2 n j F hF).
Local Notation act T phi := (@current_value R h2 n F hF j T phi).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation H := (@hausdorff_measure R IT j).
Local Notation char A hA := (@euclidean_characteristic_current R h2 n A hA).
Variable (A : set X) (hA : measure_measurable Leb A).
Hypothesis hNormal : @is_locally_normal_current R h2 n F hF n (char A hA).
Local Notation S := (bd (char A hA)).
Local Notation G := (@current_ambient_variation R h2 n j S hNormal.2).
Local Notation W := [set x : XT | NX (x-0) < 1].

(** Source for [gauss_green_tangent_point_normal]: the last line
    of the blow-up argument in 4.5.6(1), p. 479, for the actual
    density and the original local flat tangent. *)
Theorem gauss_green_tangent_point_normal (a : X) (d : R)
    (v : exterior_power X j) (L : C j) :
  0 < d -> partial_function_graph (@metric_density R XT j G) a d%:E ->
  (simple v \/ j = 0%N) -> exterior_norm h2 hInner v = 1 ->
  @is_current_density_action R h2 n j
    (measure_restrict H [set z : X | FedererSimple.T v z]) (fun _ =>
      d *: v) L ->
  @is_current_local_flat_limit_at_infinity R h2 n j
    (fun r hr => @current_tangent_rescale R h2 n j a r hr S) L ->
  partial_function_graph (@metric_density R XT j G) a 1%E /\
    exists u : X, @is_gauss_green_exterior_normal R n A a u.
Proof.
move=> hd hDensity hSimple hUnit hAct hLimit.
have [u [hN [hu [hIn [hOut hGerm]]]]] :=
  @gauss_green_tangent_halfspace_model R h2 j v d L hSimple hUnit hAct.
pose N := @gauss_green_interior_halfspace R n 0 u.
have hW : @open XT W.
  rewrite openE=> x hx.
  apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).1.
  exact: (@norm_open_ball_domain_interior R X NX hNX 0 1 x hx).
have hConnected : @connected XT W := @norm_inner_convex_connected R X NX hNX W
  (@norm_open_ball_convex R X NX hNX 0 1).
have hFinite : (@upper_metric_density R XT j G a < +oo)%E by rewrite hDensity.1
  ltry.
pose P := fun r => @current_dilation_map R n r @` (@euclidean_translation R n
  (-a) @` A).
pose hP := fun r hr => @gauss_green_characteristic_blowup_measurable R j a r hr
  A hA.
have hWeak phi e : 0 < e -> exists q : R, forall r (hr : 0 < r), q < r ->
    `|act (bd (char (P r) (hP r hr))) phi - act L phi| < e.
  move=> he.
  have [q [_ hq]] := @current_local_flat_implies_weak_at_infinity R h2 n j
    (fun r hr => @current_tangent_rescale R h2 n j a r hr S) L hLimit phi e he.
  exists q=> r hr hqr.
  rewrite /P /hP -(@gauss_green_characteristic_blowup R h2 j a r hr A hA)
    gauss_green_blowup_boundary.
  exact: hq r hr (ltW hqr).
have [eD hPhase] := @gauss_green_blowup_model_unit_jump R h2 j A hA hNormal
  a 1 ltr01 L hFinite hWeak N hN d hd hW hConnected hIn hOut hGerm.
split; first by rewrite -eD.
exists u.
have hHalf : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
apply: (@gauss_green_phase_limit_is_exterior_normal R n A a u (1/2) hHalf hu).
have eB : @metric_closed_ball R IT 0 (1/2) =
    [set x : XT | @ball_distance R n 0 x <= 1/2].
  apply/seteqP; split=> x; by rewrite /metric_closed_ball /ball_distance /=
    inner_metric_distanceE -[0-x]opprB inner_normN.
rewrite eB; exact: hPhase.
Qed.
End GaussGreenTangentPointNormal.
