(** Federer (1969), 4.3.14, pp. 452–454: the actual radial image
    of the positive Euclidean ray times a current on the unit sphere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology num_normedtype lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormClassZeroTopology
  NormRegularity InnerNorm HilbertFormCompactness SmoothCompactSet
  EuclideanBlockCoordinates EuclideanCartesianMap EuclideanOneCoordinate
  EuclideanOneNormDifferential EuclideanNormClosedBalls MetricClosedBalls RealMetricBackground
  EuclideanClosedBallGrowth MeasurePushforward MeasureAlmostBasic
  CurrentSpaces CurrentDomain CurrentWholeSupportClosed CurrentIntegrationCriterion IsotropyGroupTopology
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation FlatBoxRigidityBoundaryMass
  EuclideanFundamentalCurrent EuclideanFundamentalCurrentVariation EuclideanCharacteristicRestriction
  HalflineCurrentSupport NormalisedCurrentSealed TopologicalBorel MeasureUP MeasureBasic
  AlternatingPairing ExteriorPowers FiniteCoordinates FiniteExteriorPowers
  EuclideanDistributionMeasureContext CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  MeasureRestriction MeasureSubsetIntegral SummableRealFunctionUP EuclideanLebesgueDimensions
  CurrentAmbientCartesianProduct CurrentAmbientCartesianSupport CurrentCartesianCompact
  CurrentConeHomotopySealed CurrentJoinPointAmbientCone CurrentPushforwardSealed
  CurrentProperSupport CurrentProperSupportRestriction AdmissibleDeformationPushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConePositiveRay.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation Y := (R_n R 1).
Local Notation N := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation YT := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 1))).
Local Notation U := (@setT Y).
Local Notation hU := (fun (x : Y) (_ : True) => norm_full_domain_interior N x).
Local Notation UT := (current_domain R 1 U).
Local Notation C := (@current_space R h2 1 U hU 1).
Local Notation time := (@euclidean_one_project R).
Local Notation E := (@euclidean_fundamental_current R h2 1).
Local Notation rep := (@euclidean_fundamental_current_representable R h2 1).
Local Notation Pos b := [set y : Y | b < time y].
Local Notation Leb := (@euclidean_lebesgue_measure R 1).

Local Lemma current_cone_ray_from_open b : @open YT (Pos b).
Proof.
exact: (@continuousP YT (real_line_metric R) time).1
  (@halfline_support_coordinate_continuous R) _ (@open_gt R b).
Qed.

Local Lemma current_cone_ray_from_measurable b : measure_measurable Leb (Pos b).
Proof.
exact: (@euclidean_distribution_measure_borel R 1 _
  (open_borel_set (@current_cone_ray_from_open b))).
Qed.

(** Federer (1969), 4.3.14, p. 454. The same ray restriction
    at an arbitrary lower endpoint describes the tail of the cone. *)
Definition current_cone_ray_from (b : R) : C :=
  @euclidean_fundamental_restricted_current R h2 1 (Pos b)
    (@current_cone_ray_from_measurable b).

(** Federer (1969), 4.3.14, p. 452, the positive ray current
    [E^1⌞(0,infinity)] as the measurable restriction of 4.1.7, p. 356. *)
Definition current_cone_positive_ray : C := current_cone_ray_from 0.

Lemma current_cone_ray_from_representable b :
  @is_integration_representable_current R h2 1 1 U hU (current_cone_ray_from b).
Proof. exact: current_measurable_restriction_representable. Qed.

Lemma current_cone_positive_ray_representable :
  @is_integration_representable_current R h2 1 1 U hU current_cone_positive_ray.
Proof. exact: current_cone_ray_from_representable. Qed.

(** Federer (1969), 4.1.7, pp. 356–358, the ordinary restriction
    integrates the constant orientation of the fundamental current
    over [(0,infinity)], as used in 4.3.14, p. 452. *)
Lemma current_cone_ray_from_action b (psi : @current_test_space R h2 1 U hU 1) :
  is_measure_subset_integral Leb (Pos b)
    (real_total_integrand (fun y => pairing (e_lambda (@coordinate_basis R 1) (ord_tuple 1))
      (@current_test_value R h2 1 U hU 1 psi y)))
    (@current_value R h2 1 U hU 1 (current_cone_ray_from b) psi)%:E.
Proof.
exact: (@euclidean_fundamental_restricted_action R h2 1 (Pos b)
  (@current_cone_ray_from_measurable b) psi).
Qed.

Definition current_cone_positive_ray_action := @current_cone_ray_from_action 0.

(** Federer (1969), 4.1.7, pp. 355–356. The support of the
    measurable restriction in 4.3.14, p. 452, is in the closed ray. *)
Lemma current_cone_ray_from_support b :
  @current_support R h2 1 U hU 1 (current_cone_ray_from b) `<=` [set t : Y | b<=time t].
Proof.
rewrite /current_cone_ray_from /euclidean_fundamental_restricted_current.
apply: (@flat_box_restriction_support_closed R h2 1 1 U hU E rep _ _ [set t : Y | b<=time t]).
- exact: (@continuous_closedP YT (real_line_metric R) time).1
    (@halfline_support_coordinate_continuous R) _ (@closed_ge R b).
by move=> z hz; exact: ltW hz.
Qed.

Definition current_cone_positive_ray_support := @current_cone_ray_from_support 0.

(** Federer (1969), 4.1.7, p. 358, the ray restriction has the
    restricted Lebesgue variation. The case [b=0] is the factor
    in the radial product of 4.3.14, p. 452. *)
Lemma current_cone_ray_from_variation b
    (hT : @is_integration_representable_current R h2 1 1 U hU (current_cone_ray_from b)) :
  @CurrentOpenAmbientVariation.value R h2 1 1 U hU (current_cone_ray_from b) hT =
    measure_restrict Leb (Pos b).
Proof.
have hM := @current_measurable_restriction_variation R h2 1 1 U hU E rep
  (@set_val Y U @^-1` Pos b) (@euclidean_restriction_set_measurable R h2 1
    (Pos b) (@current_cone_ray_from_measurable b)) hT.
rewrite current_open_ambient_variation_actual hM.
apply: funext=> B.
rewrite /measure_pushforward /measure_restrict -preimage_setI.
have eL := @euclidean_fundamental_current_variation_ambient R h2 1 rep.
exact: (congr1 (fun mu => mu (Pos b `&` B)) eL).
Qed.

(** Federer (1969), 4.1.7, pp. 357–358, and 2.7.16, pp. 134–135.
    Every ball small enough to lie in the open ray has positive
    Lebesgue variation. Thus every point in that ray lies in the
    support of the factor in 4.3.14, p. 452. *)
Lemma current_cone_ray_from_support_interior b :
  Pos b `<=` @current_support R h2 1 U hU 1 (current_cone_ray_from b).
Proof.
move=> y hy; apply: contrapT=> hOff.
pose P := current_cone_ray_from b.
pose hP := current_cone_ray_from_representable b.
pose S := @current_support R h2 1 U hU 1 P.
pose W := Pos b `&` ~` S.
have hW : @open YT W := openI (@current_cone_ray_from_open b)
  (closed_openC (@current_whole_support_closed R h2 1 1 hU P)).
have hNb : nbhs (y : YT) W.
  by move: hW; rewrite openE=> h; exact: h y (conj hy hOff).
have [r hr hBall] := (metricType_numDomainType.nbhs_mdistP (y : YT) W).1 hNb.
have hPos : 0<r/2 by rewrite divr_gt0 // ltr0n.
have hHalf : r/2<r by lra.
pose B := @metric_closed_ball R YT y (r/2).
have hBW : B `<=` W by move=> z hz; apply: hBall; exact: le_lt_trans hz hHalf.
pose mu := @CurrentOpenAmbientVariation.value R h2 1 1 U hU P hP.
have hMu := @current_open_ambient_variation_measure R h2 1 1 U hU P hP.
have hNull : mu B = 0%E := @measure_null_subset R YT mu hMu B (~` S)
  (fun z hz => (hBW z hz).2) (@current_open_ambient_variation_carried R h2 1 1 U hU P hP).
have eB : Pos b `&` B = B.
  by apply/seteqP; split=> z; [exact: (fun hz => hz.2)|move=> hz; split; [exact: (hBW z hz).1|]].
rewrite /mu /P current_cone_ray_from_variation /measure_restrict eB in hNull.
have hV := @euclidean_norm_closed_ball_measure R 1 y (r/2) hPos.
change (Leb B = (euclidean_closed_unit_volume R 1 * (r/2)^+1)%:E) in hV.
have hStrict : (0 < Leb B)%E.
  rewrite hV lte_fin; exact: mulr_gt0 (@euclidean_closed_unit_volume_laws R 1).2 (exprn_gt0 _ hPos).
by rewrite hNull ltxx in hStrict.
Qed.
End CurrentConePositiveRay.

Section CurrentConeRadialProduct.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hN d)).
Local Notation U d := (@setT (X d)).
Local Notation hU d := (fun (x : X d) (_ : True) => norm_full_domain_interior (N d) x).
Local Notation C d j := (@current_space R h2 d (U d) (hU d) j).
Local Notation spt d j := (@current_support R h2 d (U d) (hU d) j).
Local Notation q := (1+n)%N.
Local Notation j := (1+k)%N.
Local Notation S := [set x : X n | N n x = 1].
Local Notation im := (fun (_ : X q) (_ : True) => (Logic.I : True)).
Local Notation ray := (@current_cone_positive_ray R h2).
Local Notation prod Q := (@current_ambient_cartesian_product R h2 1 n 1 k ray Q).
Local Notation split := (@euclidean_block_split R 1 n).
Local Notation join := (@euclidean_block_join R 1 n).
Local Notation time := (@euclidean_one_project R).

(** Federer (1969), 4.3.14, p. 452, [h(t,x)=tx]. This is
    the ambient affine cone homotopy of 4.1.10, p. 364, at zero. *)
Definition current_cone_radial_map : X q -> X n := @CurrentConeHomotopy.value R n 0.

Lemma current_cone_radial_map_values z :
  current_cone_radial_map z = time (split z).1 *: (split z).2.
Proof.
pose a := split z.
have he : join (euclidean_one_embed (time a.1),a.2) = z.
  by rewrite euclidean_one_projectK /a euclidean_block_splitK.
rewrite -{1}he /current_cone_radial_map CurrentConeHomotopy.laws.
by rewrite scaler0 add0r.
Qed.

Lemma current_cone_radial_map_smooth : norm_class_all_orders (hN q) (hN n) (U q)
  current_cone_radial_map.
Proof. exact: (@current_cone_homotopy_full_smooth R n 0). Qed.

(** Federer (1969), 4.3.14, pp. 452–454 and 4.1.7, p. 359. On the
    product support [t>=0] and [|x|=1], so [|h(t,x)|=t]. A compact
    bound [L] on image norms confines the inverse image to the
    product of closed balls with radii [L] and one. *)
Lemma current_cone_radial_cartesian_proper (P : C 1 1) (Q : C n k) :
  spt 1 1 P `<=` [set t : X 1 | 0 <= time t] -> spt n k Q `<=` S ->
  @is_current_proper_on_support R h2 q n j (U q) (hU q) (U n)
    (@current_ambient_cartesian_product R h2 1 n 1 k P Q) current_cone_radial_map im.
Proof.
move=> hP hQ.
pose F := @current_ambient_cartesian_product R h2 1 n 1 k P Q.
pose H := current_cone_radial_map.
apply: (@current_proper_support_compact_loci R h2 q n (U q) (hU q) (U n) H im j
  F).2=> K.
pose A := smooth_compact_carrier K.
have [L hL] := @admissible_compact_norm_bound R n A (smooth_compact_is_compact K).
pose B d r := @metric_closed_ball R (XT d) 0 r.
have hRect : @compact (XT q) (euclidean_cartesian_set (B 1 L) (B n 1)).
  exact: (@current_cartesian_compact R 1 n (B 1 L) (B n 1)
    (@euclidean_norm_closed_ball_compact R 1 0 L) (@euclidean_norm_closed_ball_compact R n 0 1)).
have hA : @closed (XT n) A := compact_closed (@metric_hausdorff R (XT n))
  (smooth_compact_is_compact K).
have hH : continuous (fun z : XT q => (H z : XT n)).
  move=> z; exact: (@norm_class_zero_continuous_at R (X q) (X n) (N q) (N n)
    (hN q) (hN n) (U q) H z (norm_class_continuous (current_cone_radial_map_smooth 0%N)) Logic.I).
have hPre := (@continuous_closedP (XT q) (XT n) H).1 hH _ hA.
have hSupp := @current_whole_support_closed R h2 q j (hU q) F.
change (@compact (XT q) (spt q j F `&` (H @^-1` A))).
apply: (@subclosed_compact (XT q) _ _ (closedI hSupp hPre) hRect)=> z [hz hAz].
rewrite /F current_ambient_cartesian_support in hz.
have [ht hx] : (spt 1 1 P (split z).1 /\ spt n k Q (split z).2) := hz.
have ht0 := hP _ ht.
have hx1 := hQ _ hx.
have hB := hL _ hAz.
rewrite /H current_cone_radial_map_values inner_normZ (ger0_norm ht0) hx1 mulr1 in hB.
change (B 1 L (split z).1 /\ B n 1 (split z).2).
rewrite /B !euclidean_norm_closed_ballE /= !subr0.
split; last by rewrite /= hx1.
by rewrite /= euclidean_one_norm_coordinate (ger0_norm ht0).
Qed.

Lemma current_cone_radial_product_proper (Q : C n k) :
  spt n k Q `<=` S ->
  @is_current_proper_on_support R h2 q n j (U q) (hU q) (U n)
    (prod Q) current_cone_radial_map im.
Proof.
exact: (@current_cone_radial_cartesian_proper ray Q (@current_cone_positive_ray_support R h2)).
Qed.

(** Federer (1969), 4.3.14, p. 452, the actual
    [h#((E^1⌞(0,infinity)) × Q)] with the sphere support hypothesis. *)
Definition current_cone_radial_product (Q : C n k) (hQ : spt n k Q `<=` S) : C n j :=
  @CurrentPushforward.value R h2 q n j (U q) (U n) (hU q) (hU n)
    (prod Q) current_cone_radial_map im current_cone_radial_map_smooth
    (current_cone_radial_product_proper hQ).
End CurrentConeRadialProduct.
