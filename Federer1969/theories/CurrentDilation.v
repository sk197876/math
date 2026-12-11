(** Federer (1969), 4.2.8, p. 405: the dilations
    mu_e : R^n -> R^n, mu_e(x) = e x, for 0 < e < oo, and the
    identity ||mu_e# T|| = e^m mu_e# ||T|| for every m dimensional
    current T in R^n representable by integration.  The map mu_e is
    linear, hence of class oo, and proper with the inverse mu_(1/e),
    so the support-proper pushforward of 4.1.7, p. 359, applies to
    every current.  The inequality <= follows from the weighted image
    bound of 4.1.7, p. 359, because Lambda_m D mu_e = e^m on
    Lambda_m R^n; the reverse inequality follows by applying the same
    bound to mu_(1/e) and mu_(1/e)# mu_e# T = T. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP RealNormUP NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading ExteriorMaps
  ExteriorMapScaling CurrentDomain CurrentCoefficientNorms CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMapDifferential
  CurrentImageDensityPairing CurrentProperSupport CurrentProperSupportDomain
  CurrentInvertibleMapProperSupport CurrentEuclideanLinearSmooth
  CurrentOpenIdentitySmooth SmoothFormPullbackComposition
  CurrentPushforwardSealed CurrentPushforwardWeight
  CurrentPushforwardVariation CurrentPushforwardComposition
  CurrentPushforwardMapAgreement CurrentPushforwardDataIndependence
  CurrentPushforwardCongruence CurrentLipschitzPushforwardSmooth
  PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition
  PartialZeroExtension ExtendedRealOrderTopology MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureDensityUP MeasureDensity MeasureDensityTransfer
  MeasurePushforward MeasureScaleIntegral MeasureSubsetIntegral
  MeasureStepIntegralIdentification MeasureUpperIntegralScale
  MeasureBoundGraphEquivalence MeasureCharacteristicRegular
  CharacteristicFunctionUP CharacteristicFunctionSealed RegularMeasureUP
  BorelRegularMeasureUP RadonMeasureUP RadonBorelRegularity
  RealSubsetIntegralGraph SummableRealFunctionUP
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_dilation_constant_density]: a strictly
    positive constant density c multiplies a regular measure by c,
    Federer 2.4.3(5), p. 82, 2.4.5, p. 84, and 2.4.10, p. 85;
    supporting the factor e^m in 4.2.8, p. 405. *)
Lemma current_dilation_constant_density (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (c : R) :
  is_regular_measure mu -> 0 < c ->
  measure_with_density mu (real_total_integrand (fun _ => c)) =
    measure_scale c mu.
Proof.
move=> hr hc; apply: funext=> A.
rewrite (measure_with_density_laws mu _ A) /measure_subset_upper_integral.
pose s := @CharacteristicFunction.value R X A.
have hs := @CharacteristicFunction.laws R X A.
have hOn x : A x -> c * s x = c.
  by move=> hx; have -> : s x = 1 := characteristic_on_set hs hx;
    rewrite mulr1.
have hOff x : ~ A x -> c * s x = 0.
  by move=> hx; have -> : s x = 0 := characteristic_off_set hs hx;
    rewrite mulr0.
have hGraph := @real_subset_total_graph R X A (fun _ => c)
  (fun x => c * s x) hOn hOff.
rewrite (measure_upper_integral_graph_equivalent mu hGraph).
have hScale x y : partial_function_graph
    (real_total_integrand (fun x => c * s x)) x y <->
  partial_function_graph (partial_extended_function_scale c
    (partial_real_function_embed (partial_function_total s))) x y.
  rewrite real_total_integrand_graph; split.
  - move=> <-; exists (s x)%:E; split; last by rewrite EFinM.
    exact/real_total_integrand_graph.
  - move=> [z [hz <-]].
    move/real_total_integrand_graph: hz=> <-.
    by rewrite EFinM.
rewrite (measure_upper_integral_graph_equivalent mu hScale).
rewrite (measure_upper_integral_positive_scale hm _ hc).
by rewrite (regular_measure_characteristic_upper_integral hm hs hr).
Qed.

Section CurrentDilation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation rep := (@is_integration_representable_current R h2 n m
  Full hFull).
Local Notation variation T hT := (@NormalisedCurrent.measure R h2 n m
  Full hFull T hT).

(** Source for [current_dilation_hom]: the linear map
    mu_e(x) = e x of Federer 4.2.8, p. 405. *)
Definition current_dilation_hom (e : R) : Hom X X :=
  e *: hom_of_linear (linear_id X).

(** Source for [current_dilation_map]: the dilation
    mu_e : R^n -> R^n of Federer 4.2.8, p. 405. *)
Definition current_dilation_map (e : R) : X -> X := current_dilation_hom e.

(** Source for [current_dilation_mapE]: mu_e(x) = e x,
    Federer 4.2.8, p. 405. *)
Lemma current_dilation_mapE e x : current_dilation_map e x = e *: x.
Proof.
by rewrite /current_dilation_map /current_dilation_hom hom_scaleE
  hom_of_linearE.
Qed.

(** Source for [current_dilation_image]: mu_e maps R^n
    into R^n, Federer 4.2.8, p. 405. *)
Lemma current_dilation_image e : forall x, Full x -> Full
  (current_dilation_map e x).
Proof. by []. Qed.

(** Source for [current_dilation_smooth]: mu_e is of
    class oo, as needed for its use in 4.1.7, p. 359, in
    Federer 4.2.8, p. 405. *)
Lemma current_dilation_smooth e :
  norm_class_all_orders hNX hNX Full (current_dilation_map e).
Proof. exact: (@current_euclidean_linear_smooth R n n _ Full hFull). Qed.

(** Source for [current_dilation_differential]: D mu_e(x) =
    mu_e at every x, by 3.1.1, p. 209, supporting Federer 4.2.8,
    p. 405. *)
Lemma current_dilation_differential e x :
  @current_map_differential R n n Full (current_dilation_map e) x =
    current_dilation_hom e.
Proof.
apply: current_map_differential_unique.
exact: (@current_euclidean_linear_differential R n n _ Full hFull x I).
Qed.

(** Source for [current_dilation_cancel]: mu_(1/e) o mu_e is
    the identity for 0 < e, Federer 4.2.8, p. 405. *)
Lemma current_dilation_cancel e x : 0 < e ->
  current_dilation_map e^-1 (current_dilation_map e x) = x.
Proof.
move=> he; rewrite !current_dilation_mapE scalerA mulVf ?scale1r //.
by rewrite gt_eqF.
Qed.

(** Source for [current_dilation_proper]: mu_e is proper
    on the support of every current, since mu_(1/e) is a
    continuous inverse; this is the hypothesis of 4.1.7,
    p. 359, used in Federer 4.2.8, p. 405. *)
Lemma current_dilation_proper e (he : 0 < e) (T : C) :
  @is_current_proper_on_support R h2 n n m Full hFull Full T
    (current_dilation_map e) (current_dilation_image e).
Proof.
apply: (@current_invertible_map_proper_on_support R h2 n n m Full Full
  hFull T _ (current_dilation_map e^-1)).
- by [].
- by move=> x _; exact: current_dilation_cancel.
- move=> y _; rewrite -[e in current_dilation_map e]invrK.
  by apply: current_dilation_cancel; rewrite invr_gt0.
- exact: norm_class_continuous (current_dilation_smooth e^-1 0).
Qed.

(** Source for [current_dilation]: the image mu_e# T of
    Federer 4.2.8, p. 405, defined by 4.1.7, p. 359. *)
Definition current_dilation e (he : 0 < e) (T : C) : C :=
  @CurrentPushforward.value R h2 n n m Full Full hFull hFull T
    (current_dilation_map e) (current_dilation_image e)
    (current_dilation_smooth e) (@current_dilation_proper e he T).

(** Source for [current_dilation_domain_map]: mu_e as a map
    of the domain type of the currents, used for the image
    measure mu_e# ||T|| in Federer 4.2.8, p. 405. *)
Definition current_dilation_domain_map e : UT -> UT :=
  @current_map_on_domain R n n Full Full (current_dilation_map e)
    (current_dilation_image e).

(** Source for [current_dilation_variation_congruence]: the
    variation measure depends only on the current, supporting
    Federer 4.2.8, p. 405. *)
Lemma current_dilation_variation_congruence (T S : C) (hT : rep T)
    (hS : rep S) : T = S -> variation T hT = variation S hS.
Proof. by move=> eTS; subst S; rewrite (Prop_irrelevance hT hS). Qed.

(** Source for [current_dilation_inverse]: mu_(1/e)# mu_e# T = T,
    by 4.1.7, p. 359, supporting the reverse inequality in
    Federer 4.2.8, p. 405. *)
Lemma current_dilation_inverse e (he : 0 < e) (he' : 0 < e^-1) (T : C) :
  current_dilation he' (current_dilation he T) = T.
Proof.
pose f := current_dilation_map e.
pose g := current_dilation_map e^-1.
pose hGFImage := @current_smooth_composite_image R n n n Full Full Full f g
  (current_dilation_image e) (current_dilation_image e^-1).
pose hGF := @current_smooth_composite_class R n n n Full Full f g
  (current_dilation_image e) (current_dilation_smooth e)
  (current_dilation_smooth e^-1).
have hId := @current_open_identity_smooth R n Full hFull.
have hpId : @is_current_proper_on_support R h2 n n m Full hFull Full T
    (fun x => x) (fun x (hx : Full x) => hx).
  apply: (@current_invertible_map_proper_on_support R h2 n n m Full Full
    hFull T _ (fun x => x))=> //.
  exact: norm_class_continuous (hId 0%N).
have hpGF : @is_current_proper_on_support R h2 n n m Full hFull Full T
    (fun x => g (f x)) hGFImage.
  apply: (@current_invertible_map_proper_on_support R h2 n n m Full Full
    hFull T _ (fun x => x))=> //.
  - by move=> x _; exact: current_dilation_cancel.
  - by move=> x _; exact: current_dilation_cancel.
  - exact: norm_class_continuous (hId 0%N).
have hComposition := @current_pushforward_composition R h2 n n n m
  Full Full Full hFull hFull hFull f g (current_dilation_image e)
  (current_dilation_image e^-1) (current_dilation_smooth e)
  (current_dilation_smooth e^-1) T hpGF.
have hAgreement := @current_pushforward_map_agreement R h2 n n m Full Full
  hFull hFull (fun x => g (f x)) (fun x => x) hGFImage
  (fun x (hx : Full x) => hx) hGF hId T hpGF hpId
  (fun x _ => @current_dilation_cancel e x he).
rewrite hAgreement in hComposition.
rewrite (@current_support_proper_identity_pushforward R h2 n m Full hFull)
  in hComposition.
apply: (eq_trans _ (esym hComposition)).
apply: current_pushforward_current_congruence.
exact: current_pushforward_data_independent.
Qed.

(** Source for [federer_4_2_8_representable]: mu_e# T is
    representable by integration whenever T is, Federer 4.2.8,
    p. 405, by 4.1.7, p. 359. *)
Theorem federer_4_2_8_representable e (he : 0 < e) (T : C) :
  rep T -> rep (current_dilation he T).
Proof.
move=> hT.
exact: (@current_pushforward_representable R h2 n n m Full Full hFull hFull
  T hT).
Qed.

(** Source for [current_dilation_weight]: the weight
    ||Lambda_m D mu_e (xi)|| of 4.1.7, p. 359, equals e^m almost
    everywhere for ||T||, Federer 4.2.8, p. 405. *)
Lemma current_dilation_weight e (he : 0 < e) (T : C) (hT : rep T) :
  measure_with_density (variation T hT)
    (real_total_integrand (fun x => @current_vector_mass R h2 n m
      (@current_image_density R n n m Full (current_dilation_map e)
        (@NormalisedCurrent.auxiliary_density R h2 n m Full hFull T hT)
        x))) =
  measure_scale (e ^+ m) (variation T hT).
Proof.
have hRep := @NormalisedCurrent.laws R h2 n m Full hFull T hT.
have hBase := normalised_distribution_representation_laws hRep.
have hm := distribution_representation_measure hBase.
have hr := distribution_representation_radon hBase.
have hReg := borel_regular_is_regular hm (radon_borel_regular hm hr).
rewrite -(current_dilation_constant_density hm hReg (exprn_gt0 m he)).
apply: funext=> A.
have hLaws := @measure_density_almost_equal R UT (variation T hT)
  (measure_with_density (variation T hT) (real_total_integrand
    (fun x => @current_vector_mass R h2 n m
      (@current_image_density R n n m Full (current_dilation_map e)
        (@NormalisedCurrent.auxiliary_density R h2 n m Full hFull T hT)
        x)))) hm _ (real_total_integrand (fun _ => e ^+ m))
  (measure_with_density_laws _ _).
rewrite hLaws; first by rewrite (measure_with_density_laws _ _ A).
apply: (@measure_almost_everywhere_mono R UT _ hm _ _ _
  (normalised_distribution_density_unit_norm hRep))=> x hx.
exists (e ^+ m)%:E; split; apply/real_total_integrand_graph=> //.
congr (_%:E).
rewrite /current_image_density current_dilation_differential.
have hScaleMap := @exterior_power_map_scale R X X (linear_id X)
  (hom_as_linear (current_dilation_hom e)) e.
rewrite hScaleMap; last first.
  by move=> v; rewrite hom_as_linearE -/(current_dilation_map e v)
    current_dilation_mapE.
rewrite exterior_power_map_identity.
rewrite (real_seminorm_scale (@current_vector_mass_real_norm R h2 n m).1).
by rewrite hx mulr1 ger0_norm // exprn_ge0 // ltW.
Qed.

(** Source for [federer_4_2_8_upper]: ||mu_e# T|| <=
    e^m mu_e# ||T||, Federer 4.2.8, p. 405, from the image
    bound of 4.1.7, p. 359. *)
Theorem federer_4_2_8_upper e (he : 0 < e) (T : C) (hT : rep T)
    (hS : rep (current_dilation he T)) B :
  (variation (current_dilation he T) hS B <=
    measure_scale (e ^+ m) (measure_pushforward
      (current_dilation_domain_map e) (variation T hT)) B)%E.
Proof.
have hBound := @current_pushforward_weighted_variation_bound R h2 n n m
  Full Full hFull hFull T hT (current_dilation_map e)
  (current_dilation_image e) (current_dilation_smooth e)
  (@current_dilation_proper e he T) hS B.
by rewrite /current_pushforward_weight current_dilation_weight in hBound.
Qed.

(** Source for [federer_4_2_8]: ||mu_e# T|| = e^m mu_e# ||T||
    for every m dimensional current T in R^n representable by
    integration, Federer 4.2.8, p. 405. *)
Theorem federer_4_2_8 e (he : 0 < e) (T : C) (hT : rep T)
    (hS : rep (current_dilation he T)) :
  variation (current_dilation he T) hS =
    measure_scale (e ^+ m) (measure_pushforward
      (current_dilation_domain_map e) (variation T hT)).
Proof.
apply: funext=> B; apply/eqP; rewrite eq_le federer_4_2_8_upper /=.
have he' : 0 < e^-1 by rewrite invr_gt0.
pose S := current_dilation he T.
have hT' := federer_4_2_8_representable he' hS.
have hBound := @federer_4_2_8_upper e^-1 he' S hS hT'
  (current_dilation_domain_map e @^-1` B).
rewrite (current_dilation_variation_congruence hT' hT
  (@current_dilation_inverse e he he' T)) in hBound.
have hPreimage : current_dilation_domain_map e^-1 @^-1`
    (current_dilation_domain_map e @^-1` B) = B.
  apply: funext=> y; rewrite /preimage /=.
  congr (B _); apply: val_inj=> /=.
  by rewrite -[in RHS](current_dilation_cancel (val y) he')
    invrK.
rewrite /measure_scale /measure_pushforward hPreimage in hBound.
rewrite /measure_scale /measure_pushforward.
have hPositive : (0 <= (e ^+ m)%:E)%E.
  by rewrite lee_fin exprn_ge0 // ltW.
have hScale := lee_wpmul2l hPositive hBound.
rewrite muleA -EFinM -exprMn mulfV ?gt_eqF // expr1n mul1e in hScale.
exact: hScale.
Qed.
End CurrentDilation.
