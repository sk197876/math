(** Federer (1969), 4.5.6, p. 479. A fixed closed-ball cut of each
    characteristic blow-up is normal, with a bound depending only
    on the radius and the boundary variation in the ball. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanNormClosedBalls EuclideanCharacteristicCurrent
  EuclideanCharacteristicRestriction
  EuclideanRestrictedCompactSupport EuclideanRestrictedCurrentSets
  CurrentSpaces CurrentDomain CurrentBoundary CurrentIntegrationCriterion
  CurrentAmbientVariation CurrentCharacteristicSupportClosure
  CurrentSupportGeometry
  CurrentMassSealed CurrentMassRepresentation CurrentFiniteMassRepresentation
  NormalisedCurrentSealed NormalCurrentsUP SmoothCompactSet MetricClosedBalls
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityLocalReplacement
  CurrentSlicesUP CurrentSliceMass CurrentMeasurableRestriction
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction
  RadonMeasureUP IsotropyGroupTopology DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP
  GaussGreenGermRestriction GaussGreenCharacteristicRepresentation
  GaussGreenClosedBallCutBound GaussGreenShellVolumeBound
  GaussGreenLocalNormalCompactPlateau.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenCharacteristicBallCut.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := (j.+1).
Local Notation X := (R_n R n).
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hInner).
Local Notation hN := (inner_norm_real_norm hInner).
Local Notation XT := (real_norm_metric_space hN).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Local Notation FT := (current_domain R n F).
Local Notation C k := (@current_space R h2 n F hF k).
Local Notation Bd := (@current_boundary R h2 n j F hF).
Local Notation rep k := (@is_integration_representable_current R h2 n k F hF).
Local Notation mu k T hT := (@NormalisedCurrent.measure R h2 n k F hF T hT).
Local Notation ambient k T hT := (@current_ambient_variation R h2 n k T hT).
Local Notation M k := (@CurrentMass.value R h2 n k F hF).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation char A hA := (@euclidean_characteristic_current R h2 n A hA).
Variable (a : X) (r : R).
Local Notation u := (@ball_distance R n a).
Local Notation B t := ([set x : XT | u x <= t]).
Local Notation K t := (@closed_ball_index R n a t).
Local Notation H := (euclidean_unit_ball_volume R n).
Local Notation p := (H * (n%:R : R) * (r+1)^+j).
Local Notation hB t := (@compact_euclidean_region_measurable R n (B (t)%R)
  (@closed_ball_set_compact R n a (t)%R)).

(** Source for [gauss_green_characteristic_ball_cut_measurable]: the
    set of the actual top characteristic cut by the closed ball
    in Federer 4.5.6, p. 479. *)
Lemma gauss_green_characteristic_ball_cut_measurable (A : set X) :
  measure_measurable Leb A -> measure_measurable Leb (A `&` B r).
Proof.
move=> hA.
exact: (@measure_measurable_intersection R X Leb hm A (B r) hA (hB r)).
Qed.

(** Source for [gauss_green_characteristic_ball_cut]: a measurable
    characteristic current cut by the closed ball is the actual
    characteristic current of the intersection, in 4.5.6, p. 479. *)
Lemma gauss_green_characteristic_ball_cut A (hA : measure_measurable Leb A)
    (hT : rep n (char A hA)) :
  @ball_restriction R h2 n n (char A hA) hT a r =
    char (A `&` B r) (gauss_green_characteristic_ball_cut_measurable hA).
Proof.
rewrite /ball_restriction.
move: hT; rewrite !euclidean_characteristic_current_restriction=> hTR.
exact: (@euclidean_restricted_current_intersection R h2 n A (B r)
  hA (hB r) (gauss_green_characteristic_ball_cut_measurable hA) hTR).
Qed.

(** Source for [gauss_green_ball_as_metric_ball]:
    The slicing distance defines the same closed ball as the
    inner metric in the compactness argument of Federer 4.5.6,
    p. 479. *)
Local Lemma gauss_green_ball_as_metric_ball t :
  B t = @metric_closed_ball R (inner_metric_space hInner) a t.
Proof.
apply: funext=> x; apply: propext.
change (is_true (N (x-a) <= t) <-> is_true (N (a-x) <= t)).
by rewrite -[a-x]opprB inner_normN.
Qed.

(** Source for [gauss_green_ball_open_measurable]:
    The subtype preimage of an ambient open set is measurable
    for the Radon variation, as used to localize the ball cut in
    Federer 4.5.6, p. 479. *)
Local Lemma gauss_green_ball_open_measurable k (T : C k) (hT : rep k T)
    (W : set XT) : open W ->
  measure_measurable (mu k T hT) [set x : FT | W (set_val x)].
Proof.
move=> hW.
have hL := @NormalisedCurrent.laws R h2 n k F hF T hT.
apply: (radon_open_measurable (distribution_representation_radon
  (normalised_distribution_representation_laws hL))).
exact: (@continuousP FT XT (set_val : FT -> XT)).1
  (@set_type_val_continuous XT F) _ hW.
Qed.

(** Source for [gauss_green_characteristic_ball_cut_normal_mass]:
    the ball cut has the mass bound from the fixed-radius annulus
    estimate and the source boundary mass, as used for compactness
    of the blown-up characteristic sets in Federer 4.5.6, p. 479. *)
Theorem gauss_green_characteristic_ball_cut_normal_mass A
    (hA : measure_measurable Leb A) (hr : 0 < r) b
    (hTA : @is_locally_normal_current R h2 n F hF n (char A hA)) :
  (ambient j (Bd (char A hA)) hTA.2 (B r) <= b%:E)%E ->
  let Q := char (A `&` B r)
    (gauss_green_characteristic_ball_cut_measurable hA) in
  @normal_currents_supported_in R h2 n F hF n (K r) Q /\
    (@current_normal_mass R h2 n F hF n Q <= (H*r^+n + (p+b))%:E)%E.
Proof.
move=> hb Q.
pose T := char A hA.
pose u0 := @ball_distance R n a.
pose hu := @ball_distance_continuous R n a.
have [W [S [hW hK hS hTop hBoundary]]] :=
  @gauss_green_local_normal_compact_plateau R h2 n j (K (r+1)) T hTA.
have hSub : B r `<=` W.
  move=> x hx; apply: hK.
  apply: le_trans hx _; by rewrite lerDl.
have hWTop := @gauss_green_ball_open_measurable n T hTA.1 W hW.
have hWTopS := @gauss_green_ball_open_measurable n S hS.1.1 W hW.
have hWBd := @gauss_green_ball_open_measurable j (Bd T) hTA.2 W hW.
have hWBdS := @gauss_green_ball_open_measurable j (Bd S) hS.1.2 W hW.
have eEq B0 (hB0 : B0 `<=` W) := @gauss_green_germ_variation R h2 n n W hW
  T S hTA.1 hS.1.1 hTop hWTop hWTopS B0 hB0.
have eb := @gauss_green_germ_variation R h2 n j W hW
  (Bd T) (Bd S) hTA.2 hS.1.2 hBoundary hWBd hWBdS (B r) hSub.
have hPos : 0 <= p.
  have hH : 0 <= H := ltW (euclidean_unit_ball_volumeE R n).2.
  by rewrite !mulr_ge0 ?hH ?ler0n ?exprn_ge0 ?addr_ge0 ?ler01 ?ltW.
have hShell h (hh : 0 < h < 1) :
    (mu n S hS.1.1 (@current_slice_band R n F u0 r h) <= (p*h)%:E)%E.
  pose D := [set x : XT | r < u x < r+h].
  have hD : D `<=` W.
    move=> x /andP [_ hx]; apply: hK.
    change (is_true (u x <= r+1)).
    have hStep : r+h < r+1 by rewrite ltrD2l (andP hh).2.
    exact: ltW (lt_trans hx hStep).
  change (is_true (ambient n S hS.1.1 D <= (p*h)%:E)%E).
  rewrite -(eEq D hD).
  rewrite (@gauss_green_characteristic_ambient_variation R h2 n A hA hTA.1).
  have hBD : A `&` D `<=` B (r+h) `\` B r.
    move=> x [_ /andP [hx hx']]; split; first exact: ltW hx'.
    by move=> hle; move: hx; rewrite ltNge hle.
  rewrite /measure_restrict.
  apply: le_trans (@measure_mono R X Leb hm _ _ hBD) _.
  rewrite !gauss_green_ball_as_metric_ball.
  exact: (@gauss_green_shell_volume_bound R j a r h (ltW hr) hh).
have hBd : (M j (Bd (@ball_restriction R h2 n n S hS.1.1 a r)) <= (p+b)%:E)%E.
  apply: (@gauss_green_closed_ball_cut_boundary_mass R h2 n j S hS a r
    p b hPos hShell).
  change (is_true (ambient j (Bd S) hS.1.2 (B r) <= b%:E)%E).
  by rewrite -eb.
have eCut : @ball_restriction R h2 n n T hTA.1 a r =
    @ball_restriction R h2 n n S hS.1.1 a r.
  exact: (@gauss_green_germ_cut R h2 n n W hW T S hTA.1 hS.1.1
    hTop hWTop hWTopS (B r) hSub
    (@current_slice_closed_sublevel_measurable R h2 n F hF u0 hu n T hTA.1 r)
    (@current_slice_closed_sublevel_measurable R h2 n F hF u0 hu n S hS.1.1 r)).
have eQ : @ball_restriction R h2 n n T hTA.1 a r = Q.
  exact: (@gauss_green_characteristic_ball_cut A hA hTA.1).
rewrite -eCut eQ in hBd.
pose hQ := @euclidean_characteristic_current_representable R h2 n
  (A `&` B r) (gauss_green_characteristic_ball_cut_measurable hA).
have hSpt : @current_support R h2 n F hF n Q `<=` smooth_compact_carrier (K r).
  apply: subset_trans (@euclidean_characteristic_current_support_closure R h2 n
    (A `&` B r) (gauss_green_characteristic_ball_cut_measurable hA)) _.
  have hClosed : @closed XT (B r) :=
    compact_closed (@metric_hausdorff R XT) (@closed_ball_set_compact R n a r).
  change (@closure XT (A `&` B r) `<=` B r).
  have hAB : A `&` B r `<=` B r by move=> x hx; exact hx.2.
  have hCl : @closure XT (A `&` B r) `<=` @closure XT (B r).
    exact: closureS hAB.
  by rewrite -((closure_id _).1 hClosed) in hCl.
split.
- split; last exact hSpt.
  split; last exact:
    (@current_support_compact_bound R h2 n n F hF (K r) Q hSpt).
  split; first exact hQ.
  exact: (@current_finite_mass_representation R h2 n j F hF (Bd Q)
    (le_lt_trans hBd (ltry _))).
have hMass : (M n Q <= (H*r^+n)%:E)%E.
  rewrite /Q [M n _](@current_represented_mass_total R h2 n n F hF _ hQ).
  change (is_true (ambient n Q hQ setT <= (H*r^+n)%:E)%E).
  rewrite /Q (@gauss_green_characteristic_ambient_variation R h2 n
    (A `&` B r) (gauss_green_characteristic_ball_cut_measurable hA) hQ)
    /measure_restrict setIT.
  have hAB : A `&` B r `<=` B r by move=> x hx; exact hx.2.
  apply: le_trans (@measure_mono R X Leb hm _ _ hAB) _.
  rewrite gauss_green_ball_as_metric_ball.
  by rewrite (@euclidean_closed_ball_normalized_volume R n a r (ltW hr)).
rewrite /= EFinD.
exact: leeD hMass hBd.
Qed.
End GaussGreenCharacteristicBallCut.
