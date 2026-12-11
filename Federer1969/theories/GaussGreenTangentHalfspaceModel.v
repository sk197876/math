(** Federer (1969), 4.5.6, pp. 478–479. The plane current with
    the actual unit tangent orientation is locally the boundary
    of the correctly oriented characteristic halfspace. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerOwnNormTopology NormMetric NormDifferentialUP
  NormOpenDomainLaws NormBoundedLinearTopology HilbertFormCompactness
  BilinearNegation
  FiniteCoordinates OrthogonalMaps OrthogonalFinite EuclideanLinearMaps
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  EuclideanBallVolume
  ExteriorGrading ExteriorMaps ExteriorNorm SimpleElementary ModuleQuotient
  AssociatedSubspace MetricClosedBalls HausdorffMeasure
  HausdorffClosedCoverAgreement
  BorelRegularMeasureUP TopologicalBorel MeasureUP MeasureBasic
  MeasureRestriction
  CurrentSpaces CurrentBoundary CurrentEvaluation CurrentDensityAction
  CurrentOpenRestriction CurrentOpenRestrictionBoundary
  CurrentOpenDensityActionUP
  CurrentOpenDensityActionScale EuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicLocalEquality MeasureIntegralUniqueness
  GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry GaussGreenMiddleFaceGeometry
  GaussGreenHalfBoxHausdorffBoundary GaussGreenNegativeHalfBoxHausdorffBoundary
  GaussGreenExteriorNormal GaussGreenExteriorNormalUniqueness
  GaussGreenHalfBallDensity
  GaussGreenTangentPlaneCoordinates GaussGreenOrthogonalHalfBox
  GaussGreenFrameLocalSets
  GaussGreenOpenDensityGerm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenTangentHalfspaceModel.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := (j.+1).
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hInner).
Local Notation hNX := (inner_norm_real_norm hInner).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space hInner).
Local Notation U := (@gauss_green_unit_cube R n).
Local Notation hU := (@gauss_green_unit_cube_interior R n).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) => @norm_full_domain_interior R X
  NX x).
Local Notation CU m := (@current_space R h2 n U hU m).
Local Notation C m := (@current_space R h2 n F hF m).
Local Notation bu := (@current_boundary R h2 n j U hU).
Local Notation bd := (@current_boundary R h2 n j F hF).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation H := (@hausdorff_measure R IT j).
Local Notation hH := (@hausdorff_measure_is_measure R IT j).
Local Notation face := (@gauss_green_middle_face R j).
Local Notation w := (@gauss_green_middle_face_vector R j).
Local Notation e0 := (@coordinate_basis R n ord0).
Local Notation W := [set x : XT | NX (x-0) < 1].
Local Notation N u := (@gauss_green_interior_halfspace R n 0 u).
Local Notation P u := (@gauss_green_exterior_halfspace R n 0 u).
Local Notation char A hA := (@euclidean_characteristic_current R h2 n A hA).

(** Source for [gauss_green_halfspace_measurable]:
    The model halfspace in Federer 4.5.6, p. 479, is open and
    Lebesgue measurable, using the opposite unit normal in 4.5.5. *)
Local Lemma gauss_green_halfspace_measurable (u : X) :
  NX u = 1 -> measure_measurable Leb (N u).
Proof.
move=> hu.
have -> : N u = P (-u).
  apply/seteqP; split=> x; by rewrite /gauss_green_interior_halfspace
    /gauss_green_exterior_halfspace /= (bilNr (@euclidean_inner_bilinear R n))
      oppr_gt0.
have hN : NX (-u) = 1 by rewrite inner_normN.
apply: (@borel_regular_borel_measurable R IT Leb hm
  (euclidean_lebesgue_borel_regular R n)).
exact: open_borel_set (@gauss_green_exterior_halfspace_open R n 0 (-u) hN).
Qed.

(** Source for [gauss_green_halfspace_ball_positive]:
    Both halfspace phases have positive volume on the testing
    ball in the unit-jump argument of Federer 4.5.6, p. 479. *)
Local Lemma gauss_green_halfspace_ball_positive (u : X) :
  NX u = 1 -> (0 < Leb (W `&` N u))%E /\ (0 < Leb (W `\` N u))%E.
Proof.
move=> hu.
have hHalf : 0 < (1/2 : R) by rewrite divr_gt0 ?ltr0n.
pose B := @metric_closed_ball R IT 0 (1/2).
have hHalf1 : (1/2 : R) < 1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have hBW : B `<=` W.
  move=> x; rewrite /B /metric_closed_ball /= inner_metric_distanceE
    -[0-x]opprB inner_normN=> hx.
  exact: le_lt_trans hx hHalf1.
have [hP hN] := @gauss_green_half_ball_volume R j 0 u hu (1/2) hHalf.
have hAlpha := (euclidean_unit_ball_volumeE R n).2.
have hPos : (0 < (euclidean_unit_ball_volume R n * (1/2)^+n / 2)%:E)%E.
  by rewrite lte_fin divr_gt0 ?ltr0n ?mulr_gt0 ?exprn_gt0.
have hMonIn : (Leb (N u `&` B) <= Leb (W `&` N u))%E.
  apply: (@measure_mono R IT Leb hm)=> x [hx hB].
  by split; first exact: (@hBW x hB).
have hMonOut : (Leb (P u `&` B) <= Leb (W `\` N u))%E.
  apply: (@measure_mono R IT Leb hm)=> x [hx hB].
  split; first exact: (@hBW x hB).
  by move=> hX; move: (lt_trans hx hX); rewrite ltxx.
rewrite /B hN in hMonIn.
rewrite /B hP in hMonOut.
exact: (conj (lt_le_trans hPos hMonIn) (lt_le_trans hPos hMonOut)).
Qed.

(** Source for [gauss_green_tangent_halfspace_model]: the original
    positive multiplicity planar current in Federer 4.5.6 agrees
    on the fixed unit ball with the same multiple of the original
    boundary of a halfspace. Both local phases have positive volume. *)
Theorem gauss_green_tangent_halfspace_model (v : exterior_power X j) (c : R) (L
  : C j) :
  (simple v \/ j = 0%N) -> exterior_norm h2 hInner v = 1 ->
  @is_current_density_action R h2 n j
    (measure_restrict H [set x : X | FedererSimple.T v x]) (fun _ =>
      c *: v) L ->
  exists (u : X) (hN : measure_measurable Leb (N u)), NX u = 1 /\
    (0 < Leb (W `&` N u))%E /\ (0 < Leb (W `\` N u))%E /\
    @current_support R h2 n F hF j (L - c *: bd (char (N u) hN)) `<=` ~` W.
Proof.
move=> hVSimple hVUnit hL.
have [q [b [hQ hb eV]]] := @gauss_green_tangent_frame R h2 j v hVSimple hVUnit.
have [g [hGQ [hQG _]]] := @orthogonal_endomorphism_inverse_exists R X ip hInner
  n (@coordinate_basis R n) (@coordinate_basisP R n) q hQ.
pose V := [set x : XT | U (g x)].
pose hV := @gauss_green_rotated_unit_cube_interior R j g.
pose d := @euclidean_det R n q.
pose eta := d*b.
have hDNorm := euclidean_orthogonal_det hQ.
have hd : d = 1 \/ d = -1.
  case: (leP 0 d)=> hD; [left|right].
  - by move: hDNorm; rewrite (ger0_norm hD).
  by move: hDNorm; rewrite (ltr0_norm hD)=> he; rewrite -he opprK.
have hEta : eta = 1 \/ eta = -1.
  case: hd=> hd; case: hb=> hb; rewrite /eta hd hb ?mul1r ?mulN1r ?opprK;
    by [left|right].
have heEta : d * eta = b.
  rewrite /eta mulrA.
  by case: hd=> ->; rewrite ?mulrNN !mul1r.
have hb0 : b != 0 by case: hb=> ->; rewrite ?oppr_eq0 oner_neq0.
have [hUnit _] := @gauss_green_tangent_frame_normal R j q g hQ hQG.
have [A [hA [u [hu [hAU [hLoc hBox]]]]]] :
    exists (A : set IT) (hA : measure_measurable Leb A) (u : X),
    NX u = 1 /\ A `<=` U /\ (forall x, V x -> (N u x <-> (q @` A) x)) /\
    @is_open_current_density_action R h2 n j U hU (measure_restrict H face)
      (fun _ => eta *: w) (bu (@open_euclidean_characteristic_current R h2 n U
        hU A hA)).
  case: hEta=> hEta.
  - pose A := @gauss_green_negative_half_box R j.
    exists A, (@euclidean_distribution_measure_open R n A
      (@gauss_green_half_boxes_open R j).2), (q e0).
    split; first exact hUnit.
    split; first by move=> x [hx _].
    split; first exact: (@gauss_green_rotated_negative_phase R j q g hQ hGQ
      hQG).
    by rewrite hEta scale1r; exact:
      gauss_green_negative_half_box_hausdorff_boundary.
  pose A := @gauss_green_positive_half_box R j.
  exists A, (@euclidean_distribution_measure_open R n A
    (@gauss_green_half_boxes_open R j).1), (-q e0).
  split; first by rewrite inner_normN.
  split; first by move=> x [hx _].
  split; first exact: (@gauss_green_rotated_positive_phase R j q g hQ hGQ hQG).
  by rewrite hEta scaleN1r; exact: gauss_green_half_box_hausdorff_boundary.
have hN := gauss_green_halfspace_measurable hu.
have [hIn hOut] := gauss_green_halfspace_ball_positive hu.
exists u, hN; split; first exact hu.
split; first exact hIn.
split; first exact hOut.
have hAct := @gauss_green_rotated_half_box_boundary R h2 j q g hQ hGQ hQG
  A hA hAU (eta *: w) hBox.
have eField : (fun _ : X => d *: exterior_power_map q j (eta *: w)) = (fun _ : X
  => v).
  by apply: funext=> x; rewrite linearZ scalerA heEta eV.
rewrite eField in hAct.
pose M := q @` A.
pose hM := @gauss_green_rotated_box_measurable R j q g hGQ A hA.
pose res m := @current_open_restriction R h2 n m V F hV hF (fun _ _ => Logic.I).
have eChar : res n (char (N u) hN) = @open_euclidean_characteristic_current R h2
  n V hV M hM.
  exact: (@open_euclidean_characteristic_local_equal R h2 n V hV (N u) M hN hM
    hLoc).
have eBnd : res j (bd (char (N u) hN)) = @current_boundary R h2 n j V hV
    (@open_euclidean_characteristic_current R h2 n V hV M hM).
  by rewrite /res current_open_restriction_boundary -/res eChar.
rewrite -eBnd in hAct.
have eCarrier : ([set x : X | FedererSimple.T v x] `&` V) = q @` face.
  rewrite eV (@gauss_green_tangent_frame_plane R h2 j q g b hGQ hQG hb0).
  exact: (@gauss_green_rotated_middle_face R j q g hGQ hQG).
pose mu := measure_restrict H [set x : X | FedererSimple.T v x].
have hMu := measure_restrict_is_measure hH [set x : X | FedererSimple.T v x].
have hMeasV : measure_measurable mu V.
  apply: measure_restrict_measurable.
  apply: (@borel_regular_borel_measurable R IT H hH
    (@hausdorff_measure_borel_regular R IT j)).
  apply: (inner_own_norm_borel_iff hInner V).2; apply: open_borel_set.
  rewrite openE=> x hx.
  exact ((@norm_domain_interior_neighbourhood R X NX hNX V x).1 (@hV x hx)).
have hLocal := @gauss_green_open_density_restriction R h2 n j V hV L mu
  (fun _ => c *: v) hMu hMeasV hL.
have eMu : measure_restrict mu V = measure_restrict H (q @` face).
  by apply: funext=> D; rewrite /mu /measure_restrict setIA eCarrier.
rewrite eMu in hLocal.
have hAct' := @open_current_density_scale_action R h2 n j V hV
  (measure_restrict H (q @` face)) (measure_restrict_is_measure hH (q @` face))
  (fun _ => v) (res j (bd (char (N u) hN))) c hAct.
have eL : res j L = res j (c *: bd (char (N u) hN)).
  rewrite linearZ; apply: (@current_values_extensional R h2 n j V hV)=> phi.
  exact: EFin_inj (measure_integral_unique (hLocal phi) (hAct' phi)).
have hDiff := @gauss_green_open_density_germ_same R h2 n j V hV L (c *: bd (char
  (N u) hN)) eL.
have hWV : W `<=` V := @gauss_green_frame_ball_inside R j q g hQ hQG.
by move=> x hx hxW; exact: hDiff x hx (hWV x hxW).
Qed.
End GaussGreenTangentHalfspaceModel.
