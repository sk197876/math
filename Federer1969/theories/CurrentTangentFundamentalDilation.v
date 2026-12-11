(** Federer (1969), 4.3.17(1), pp. 457–458. The fundamental
    coordinate current is invariant under positive dilations.
    The exterior degree factor of 4.2.8, p. 405, cancels the
    Lebesgue factor of 2.7.16, pp. 134–135, in the actual action. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology functions.
From Federer Require Import Hom TensorUP GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates ExteriorGrading
  ExteriorMaps ExteriorMapScaling FiniteExteriorPowers AlternatingPairing
  CurrentSpaces CurrentDomain CurrentEvaluation CurrentDensityUP
  EuclideanFundamentalCurrent EuclideanFundamentalCurrentVariation
  CurrentDilation CurrentPushforwardIntegralAction CurrentImageDensityPairing
  CurrentIntegrationCriterion NormalisedCurrentSealed
  EuclideanLebesgueDimensions EuclideanFullDomainMeasure
  EuclideanPositiveAffineIntegral MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureFiniteRealScaleIntegral
  SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentFundamentalDilation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XI := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull n).
Local Notation DT := (@current_test_space R h2 n Full hFull n).
Local Notation E := (@euclidean_fundamental_current R h2 n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation ev := (@current_test_value R h2 n Full hFull n).
Local Notation value := (@current_value R h2 n Full hFull n).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation f := (@current_dilation_map R n r).
Local Notation c := (r ^+ n).

(** Source for [current_tangent_fundamental_dilation]: the
    centred plane of 4.3.17(1) is invariant under the genuine
    current dilation, including degree zero. *)
Theorem current_tangent_fundamental_dilation :
  @current_dilation R h2 n n r hr E = E.
Proof.
apply: (@current_values_extensional R h2 n n Full hFull) => phi.
pose zeta x := pairing top (ev phi x).
pose v := value E phi.
have hm := euclidean_lebesgue_is_measure R n.
have hc : 0 < c := exprn_gt0 n hr.
have hI : is_measure_integral Leb (real_total_integrand zeta) v%:E :=
  @euclidean_fundamental_current_action R h2 n phi.
have hMove := @euclidean_positive_affine_integral R n (0 : XI) r^-1
  zeta v ltac:(by rewrite invr_gt0) hI.
rewrite exprVn invrK in hMove.
have hGraph (x : XI) : r *: (x - 0) = f x.
  by rewrite subr0 current_dilation_mapE.
have eF : (fun x : XI => zeta (r *: (x - 0))) =
    (fun x : XI => zeta (f x)).
  apply: funext => x; by rewrite hGraph.
rewrite eF in hMove.
have hMultiply := @measure_finite_real_total_scale_integral R X Leb hm
  (fun x => zeta (f x)) (c^-1 * v) c hMove.
rewrite mulrA mulfV ?(lt0r_neq0 hc) // mul1r in hMultiply.
have hFullI := @euclidean_full_domain_real_integral R n
  (fun x => c * zeta (f x)) v%:E hMultiply.
pose hER := @euclidean_fundamental_current_representable R h2 n.
pose mu := @NormalisedCurrent.measure R h2 n n Full hFull E hER.
pose xi := @NormalisedCurrent.auxiliary_density R h2 n n Full hFull E hER.
have hmU := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n n Full hFull E hER)).
have eMu := @euclidean_fundamental_current_variation R h2 n hER.
have hPush := @current_pushforward_original_integral_action R h2 n n n
  Full Full hFull hFull E hER f (@current_dilation_image R n r)
  (@current_dilation_smooth R n r) (@current_dilation_proper R h2 n n r hr E)
  phi.
have hPush' : is_measure_integral mu
    (real_total_integrand (fun x : UT => c * zeta (f (set_val x))))
    (value (@current_dilation R h2 n n r hr E) phi)%:E.
  apply: (@measure_integral_almost_equal R UT mu hmU _ _ _ hPush).
  apply: (@measure_almost_everywhere_mono R UT mu hmU _ _ _
    (@euclidean_fundamental_current_auxiliary_constant R h2 n hER)).
  move=> x hx.
  exists ((c * zeta (f (set_val x)))%:E); split.
  - apply/real_total_integrand_graph.
    rewrite /current_image_density current_dilation_differential.
    have hScale := @exterior_power_map_scale R X X (linear_id X)
      (hom_as_linear (@current_dilation_hom R n r)) r.
    rewrite hScale; last first.
      by move=> y; rewrite hom_as_linearE -/(@current_dilation_map R n r y)
        current_dilation_mapE.
    rewrite exterior_power_map_identity.
    have hTop : @NormalisedCurrent.auxiliary_density R h2 n n Full hFull
        E hER x = top := hx.
    by rewrite hTop /zeta /pairing linearZ.
  exact/real_total_integrand_graph.
rewrite -eMu in hFullI.
exact: EFin_inj (measure_integral_unique hPush' hFullI).
Qed.
End CurrentTangentFundamentalDilation.
