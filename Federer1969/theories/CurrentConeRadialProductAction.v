(** Federer (1969), 4.3.14, p. 454. Evaluating the radial pushforward
    of the ray product gives the same signed integral as the radial slices. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom HomogeneousHom BoundedHom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity
  InnerNorm InnerNormalization HilbertFormCompactness GradedComponents ExteriorPowers
  FiniteCoordinates FiniteExteriorPowers
  ExteriorGrading ExteriorHomogeneousProducts InteriorOneDegree AlternatingSum
  HomogeneousSum AlternatingForms AlternatingPairing AlternatingDual ExteriorMaps
  ComassWedgeSymmetry AlternatingExtension
  EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanCartesianMap EuclideanLebesgueDimensions
  CurrentSpaces CurrentDomain CurrentDomainTransport CurrentCartesianDomain
  CurrentAmbientCartesianProduct CurrentAmbientCartesianSupport CurrentCartesianProductSealed
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentRadonSupport MultivectorDualSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  SmoothTestSpaces SmoothTestEvaluation SmoothFormPullbackUP SmoothFormPullbackSealed
  CurrentPushforwardUP CurrentPushforwardSealed CurrentPushforwardExistence CurrentMapDifferential
  CurrentDilation CurrentCompactPushforwardAlgebra CurrentCompactMapProper
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality
  MeasureSubsetIntegral MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUniqueness
  RealSubsetIntegralAgreement
  CurrentConeRadialProduct CurrentConeRadialProductTime CurrentConeRadialProductDifferential
  CurrentConeRadialPairings.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialProductAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X p := (R_n R p).
Local Notation ip p := (@euclidean_inner_productP R p).
Local Notation N p := (inner_norm (ip p)).
Local Notation hN p := (inner_norm_real_norm (ip p)).
Local Notation XT p := (real_norm_metric_space (hN p)).
Local Notation U p := (@setT (X p)).
Local Notation hU p := (fun (x : X p) (_ : True) => norm_full_domain_interior (N p) x).
Local Notation C p j := (@current_space R h2 p (U p) (hU p) j).
Local Notation DT p j := (@current_test_space R h2 p (U p) (hU p) j).
Local Notation ES p j := (@current_smooth_space R h2 p (U p) (hU p) j).
Local Notation ev p j := (@current_smooth_value R h2 p (U p) (hU p) j).
Local Notation inc p j := (smooth_test_inclusion (@current_smooth_space_laws R h2 p (U p) (hU p) j)).
Local Notation tv p j := (@current_test_value R h2 p (U p) (hU p) j).
Local Notation cv p j := (@current_value R h2 p (U p) (hU p) j).
Local Notation spt p j := (@current_support R h2 p (U p) (hU p) j).
Local Notation m := (1+n)%N.
Local Notation d := (1+k)%N.
Local Notation e := (etrans (addnC 1 k) (addn1 k)).
Local Notation AB := (@euclidean_cartesian_set R 1 n (U 1) (U n)).
Local Notation hAB := (@current_cartesian_domain_open R 1 n (U 1) (U n) (hU 1) (hU n)).
Local Notation Raw := (@current_space R h2 m AB hAB d).
Local Notation RawTest := (@current_test_space R h2 m AB hAB d).
Local Notation rawv := (@current_value R h2 m AB hAB d).
Local Notation rawtv := (@current_test_value R h2 m AB hAB d).
Local Notation ray := (@current_cone_positive_ray R h2).
Local Notation time := (@euclidean_one_project R).
Local Notation Pos := [set y : X 1 | 0 < time y].
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation H := (@current_cone_radial_map R n).
Local Notation hH := (@current_cone_radial_map_smooth R n).
Local Notation im := (fun (_ : X m) (_ : True) => (Logic.I : True)).
Local Notation S := [set x : X n | N n x = 1].
Local Notation Top := (e_lambda (@coordinate_basis R 1) (ord_tuple 1)).
Local Notation Pt y x := (@euclidean_block_join R 1 n (y,x)).

Local Lemma current_cone_transport_test p j
    (A B : set (X p)) (hA : forall x, A x -> norm_domain_interior (N p) A x)
    (hB : forall x, B x -> norm_domain_interior (N p) B x)
    (eAB : A=B) (phi : @current_test_space R h2 p B hB j) :
  exists theta : @current_test_space R h2 p A hA j,
    (forall x, @current_test_value R h2 p A hA j theta x =
      @current_test_value R h2 p B hB j phi x) /\
    (forall T, @current_value R h2 p A hA j T theta =
      @current_value R h2 p B hB j (@current_domain_transport R h2 p A hA B eAB hB j T) phi).
Proof.
subst B.
have eProof : hB=hA := Prop_irrelevance _ _.
subst hB; exists phi; split; first by [].
by move=> T; rewrite current_domain_transport_refl.
Qed.

(** Federer (1969), 4.1.7, pp. 357–359. Equality of pairings with the
    representative on the support determines the value for a represented
    current. Here it compares the two pullbacks in 4.3.14, p. 454. *)
Lemma current_cone_test_pairing_on_support (Q : C n k)
    (hR : @is_integration_representable_current R h2 n k (U n) (hU n) Q)
    (a b : DT n k) (s : R) :
  (forall x (xi : exterior_power (X n) k), spt n k Q x ->
    pairing xi (tv n k a x) = s * pairing xi (tv n k b x)) ->
  cv n k Q a = s * cv n k Q b.
Proof.
move=> hPair.
pose UT := current_domain R n (U n).
pose mu := @NormalisedCurrent.measure R h2 n k (U n) (hU n) Q hR.
pose xi := @NormalisedCurrent.auxiliary_density R h2 n k (U n) (hU n) Q hR.
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n k (U n) (hU n) Q hR).
have hm := distribution_representation_measure hBase.
have hValue (psi : DT n k) : is_measure_integral mu (real_total_integrand
    (fun z : UT => pairing (xi z) (tv n k psi (set_val z)))) (cv n k Q psi)%:E.
  have h := distribution_representation_action hBase psi.
  change (is_measure_integral mu (real_total_integrand (fun z : UT =>
    @MultivectorDual.evaluation R (X n) k (xi z) (tv n k psi (set_val z))))
    (cv n k Q psi)%:E) in h.
  have hD z := @MultivectorDual.laws R (X n) k (xi z) (tv n k psi (set_val z)).
  by rewrite (funext hD) in h.
have hs := @real_total_integral_scale R UT mu hm _ (cv n k Q b) s (hValue b).
have hAE := @current_radon_outside_support_null R h2 n k (U n) (hU n) Q hR.
have hEq : measure_almost_equal mu
    (real_total_integrand (fun z : UT => pairing (xi z) (tv n k a (set_val z))))
    (real_total_integrand (fun z : UT => s * pairing (xi z) (tv n k b (set_val z)))).
  apply: (@measure_almost_everywhere_mono R UT mu hm
    [set z : UT | spt n k Q (set_val z)] _ _ _).
  - move=> z hz; exists (pairing (xi z) (tv n k a (set_val z)))%:E; split.
    + exact/real_total_integrand_graph.
    by apply/real_total_integrand_graph; rewrite (hPair _ _ hz).
  exact: hAE.
exact: EFin_inj (measure_integral_unique
  (measure_integral_almost_equal hm (hValue a) hEq) hs).
Qed.

Local Lemma current_cone_product_degree_pairing (x : X n) (xi : exterior_power (X n) k)
    (a : A_m (X n) R^o d) :
  pairing (exterior_product (exterior_first_inclusion (X n) x) xi) a =
    (-1)^+k * pairing xi (v_interior x (form_reindex e a)).
Proof.
have hPair j (w : exterior_power (X n) j) (b : A_m (X n) R^o j) :
    pairing w b = form_include b (component_val w).
  by rewrite /form_include homogeneous_includeE pairing_form_homogeneous.
rewrite -(current_cone_radial_right_interior x xi (form_reindex e a)).
by rewrite !hPair form_reindex_include v_wedgeE exterior_productE first_inclusion_val.
Qed.

Local Notation Dil Q hQc t := (@current_compact_map_pushforward R h2 n n (U n) (U n)
  (hU n) (hU n) (@current_dilation_map R n t) (@current_dilation_image R n t)
  (@current_dilation_smooth R n t) k Q hQc).

(** Federer (1969), 4.3.14, p. 454. On the unit sphere, [DH] sends
    the time-vector factor to [x] and the spatial factor to [(mu_t)#xi].
    The right interior has the sign [(-1)^k] from 1.5.1, pp. 21–22.
    The finite integral in the conclusion is the one in 2.4.4, p. 82. *)
Lemma current_cone_radial_product_action (Q : C n k)
    (hQ : spt n k Q `<=` S) (hQc : @compact (XT n) (spt n k Q))
    (hR : @is_integration_representable_current R h2 n k (U n) (hU n) Q)
    (phi : DT n d) (psi : DT n k) :
  (forall z, tv n k psi z = v_interior (inner_normalize (ip n) z) (form_reindex e (tv n d phi z))) ->
  is_measure_subset_integral Leb Pos
    (real_total_integrand (fun y => (-1)^+k * cv n k (Dil Q hQc (time y)) psi))
    (cv n d (@current_cone_radial_product R h2 n k Q hQ) phi)%:E.
Proof.
move=> hPsi.
pose P := @current_ambient_cartesian_product R h2 1 n 1 k ray Q.
pose hProper := @current_cone_radial_product_proper R h2 n k Q hQ.
have [thetaFull hTheta] := @current_pushforward_test_replacement_exists R h2 m n d
  (U m) (U n) (hU m) (hU n) P H im hH hProper phi.
have hValue := @CurrentPushforward.laws R h2 m n d
  (U m) (U n) (hU m) (hU n) P H im hH hProper phi thetaFull hTheta.
have [theta [hThetaV hThetaA]] := @current_cone_transport_test m d AB (U m) hAB (hU m)
  (@current_cartesian_full_domain R 1 n) thetaFull.
pose Praw := @CartesianCurrentProduct.value R h2 1 n 1 k
  (U 1) (U n) (hU 1) (hU n) ray Q.
have hValRaw : cv n d (@current_cone_radial_product R h2 n k Q hQ) phi = rawv Praw theta.
  exact: (etrans hValue (esym (hThetaA Praw))).
have hInt := @current_cone_ray_product_time_integral R h2 n k Q theta.
rewrite hValRaw.
apply: (@real_subset_integral_agreement R (X 1) Leb Pos
  (fun y => cv n k Q (@current_cone_time_parameter_test R h2 n k y theta)) _ _ _ hInt).
move=> y hy.
pose t := time y.
pose F := @current_dilation_map R n t.
pose hF := @current_dilation_smooth R n t.
pose hIm := @current_dilation_image R n t.
pose hP := @current_compact_map_proper R h2 n n k (U n) (U n) (hU n) Q F hIm
  (norm_class_continuous (hF 0%N)) hQc.
have [psiQ hPsiQ] := @current_pushforward_test_replacement_exists R h2 n n k
  (U n) (U n) (hU n) (hU n) Q F hIm hF hP psi.
rewrite (@CurrentPushforward.laws R h2 n n k (U n) (U n) (hU n) (hU n)
  Q F hIm hF hP psi psiQ hPsiQ).
apply: (@current_cone_test_pairing_on_support Q hR).
move=> x xi hx.
have hxS := @hQ _ hx.
have hPre : spt m d P (Pt y x).
  rewrite /P current_ambient_cartesian_support.
  change (spt 1 1 ray (@euclidean_block_split R 1 n (Pt y x)).1 /\
    spt n k Q (@euclidean_block_split R 1 n (Pt y x)).2).
  rewrite euclidean_block_joinK.
  split; last exact hx.
  exact: (@current_cone_ray_from_support_interior R h2 0 y hy).
have [W [_ [hWP [_ hTW]]]] := hTheta.
have [Z [_ [hZQ [_ hZV]]]] := hPsiQ.
rewrite current_cone_time_parameter_pairing hThetaV (hTW _ (hWP _ hPre)) (hZV _ (hZQ _ hx)).
pose L := @current_map_differential R m n (U m) H (Pt y x).
pose M := @current_map_differential R n n (U n) F x.
rewrite (@smooth_form_pullback_values R m n d (U m) (U n) (ES n d) (ES m d)
  (ev n d) (ev m d) H _
  (@SmoothFormPullback.laws R h2 m n d (U m) (U n) (hU m) (hU n) H im hH)
  (inc n d phi) _ L Logic.I (@current_map_differential_actual R m n (U m) H hH _ Logic.I)).
rewrite (@smooth_form_pullback_values R n n k (U n) (U n) (ES n k) (ES n k)
  (ev n k) (ev n k) F _
  (@SmoothFormPullback.laws R h2 n n k (U n) (U n) (hU n) (hU n) F hIm hF)
  (inc n k psi) _ M Logic.I (@current_map_differential_actual R n n (U n) F hF _ Logic.I)).
rewrite !A_m_dual_pairing /L /M /F current_dilation_differential.
have ey : euclidean_one_embed t = y := euclidean_one_projectK y.
rewrite -{1}ey current_cone_radial_map_exterior_image current_cone_product_degree_pairing.
rewrite current_cone_radial_map_values euclidean_block_joinK current_dilation_mapE /=.
pose w := exterior_power_map (hom_as_linear (@current_dilation_hom R n t)) k xi.
change ((-1)^+k * pairing w (v_interior x (form_reindex e (tv n d phi (t *: x)))) =
  (-1)^+k * pairing w (tv n k psi (t *: x))).
by rewrite hPsi (current_cone_radial_unit_scaling hy hxS).
Qed.

(** Federer (1969), 4.3.14, p. 454. A compact pullback on the
    proper product support gives the positive-time evaluation of
    the ray product on an arbitrary compact test. *)
Lemma current_cone_radial_product_parameter_integral (Q : C n k)
    (hQ : spt n k Q `<=` S) (phi : DT n d) :
  exists theta : RawTest,
    is_measure_subset_integral Leb Pos
      (real_total_integrand (fun y=>cv n k Q (@current_cone_time_parameter_test R h2 n k y theta)))
      (cv n d (@current_cone_radial_product R h2 n k Q hQ) phi)%:E /\
    forall y x (xi : exterior_power (X n) k), Pos y -> spt n k Q x ->
      pairing xi (tv n k (@current_cone_time_parameter_test R h2 n k y theta) x) =
      pairing (exterior_product (exterior_first_inclusion (X n) x)
        (exterior_power_map (hom_as_linear (@current_dilation_hom R n (time y))) k xi))
        (tv n d phi (time y *: x)).
Proof.
pose P := @current_ambient_cartesian_product R h2 1 n 1 k ray Q.
pose hProper := @current_cone_radial_product_proper R h2 n k Q hQ.
have [thetaFull hTheta] := @current_pushforward_test_replacement_exists R h2 m n d
  (U m) (U n) (hU m) (hU n) P H im hH hProper phi.
have hValue := @CurrentPushforward.laws R h2 m n d
  (U m) (U n) (hU m) (hU n) P H im hH hProper phi thetaFull hTheta.
have [theta [hThetaV hThetaA]] := @current_cone_transport_test m d AB (U m) hAB (hU m)
  (@current_cartesian_full_domain R 1 n) thetaFull.
pose Praw := @CartesianCurrentProduct.value R h2 1 n 1 k
  (U 1) (U n) (hU 1) (hU n) ray Q.
have hValRaw : cv n d (@current_cone_radial_product R h2 n k Q hQ) phi = rawv Praw theta.
  exact: (etrans hValue (esym (hThetaA Praw))).
exists theta; split.
- by rewrite hValRaw; exact: (@current_cone_ray_product_time_integral R h2 n k Q theta).
move=> y x xi hy hx.
have hPre : spt m d P (Pt y x).
  rewrite /P current_ambient_cartesian_support.
  change (spt 1 1 ray (@euclidean_block_split R 1 n (Pt y x)).1 /\
    spt n k Q (@euclidean_block_split R 1 n (Pt y x)).2).
  rewrite euclidean_block_joinK.
  split; last exact hx.
  exact: (@current_cone_ray_from_support_interior R h2 0 y hy).
have [W [_ [hWP [_ hTW]]]] := hTheta.
rewrite current_cone_time_parameter_pairing hThetaV (hTW _ (hWP _ hPre)).
pose L := @current_map_differential R m n (U m) H (Pt y x).
rewrite (@smooth_form_pullback_values R m n d (U m) (U n) (ES n d) (ES m d)
  (ev n d) (ev m d) H _
  (@SmoothFormPullback.laws R h2 m n d (U m) (U n) (hU m) (hU n) H im hH)
  (inc n d phi) _ L Logic.I (@current_map_differential_actual R m n (U m) H hH _ Logic.I)).
rewrite A_m_dual_pairing /L.
have ey : euclidean_one_embed (time y) = y := euclidean_one_projectK y.
rewrite -{1}ey current_cone_radial_map_exterior_image.
by rewrite current_cone_radial_map_values euclidean_block_joinK.
Qed.
End CurrentConeRadialProductAction.
