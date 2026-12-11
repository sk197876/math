(** Federer (1969), 4.2.26, p. 427: for each current R_i of an
    approximating sequence, with g_i(r) = M(R_i restricted E_r),
    E_r = {x: u(x) <= r} and -oo < a < inf u(K) <= sup u(K) < b < oo,
      "int u d||R_i|| = int r d(u_# ||R_i||) r = b g_i(b) - int_a^b g_i
       dL^1".
    The file applies the generic identity [nu_layer_formula]
    (FlatChainsModNuVariationLayer.v, 2.4.18 and 2.6.7) to the variation
    measure ||Y|| of a representable current Y in R_(m,K)(U), and
    identifies g(b) = M(Y) and g(r) = M(Y restricted E_r) (4.1.7 and the
    restriction of 4.2.1): [federer_4_2_26_variation_identity].  The
    integral over [a,b) is taken with respect to alpha = L^1 restricted
    [a,b], as in 2.6.7; the hypothesis a < u < b on K is Federer's. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  ereal ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity SmoothCompactSet
  IsotropyGroupTopology CurrentDomain CurrentSpaces CurrentSupportGeometry
  CurrentMassSealed CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CurrentMassRepresentation
  CurrentRadonSupport CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentSlicesUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic MeasureUP
  MeasureBasic MeasureIntegralUP SummableRealFunctionUP
  CumulativeIntegrationByParts FlatChainsModNuVariationLayer.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuVariationIdentity.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation RectIn E p T:=
  (@is_rectifiable_current_supported_in R h2 n p U hU E T).
Local Notation hcont hLip:=
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).
Local Notation res u hLip p T hT r:=(@current_measurable_restriction R h2 n p
  U hU T hT (@current_slice_closed_sublevel R n U u r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u (hcont hLip) p
    T hT r)).

Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
Variable K:Index.

(** Source for [federer_4_2_26_variation_identity]: Federer 4.2.26,
    p. 427, "Letting g_i(r) = M(R_i restricted E_r) ... Then we apply
    2.4.18, 2.6.7 with alpha = L^1 restricted {r: r >= a} and beta =
    u_# ||R_i||, and 2.4.9, to conclude int u d||R_i|| = int r d(u_#
    ||R_i||) r = b g_i(b) - int_a^b g_i dL^1".  Direct formalisation for
    one current Y in R_(m,K)(U) in place of R_i: if int u d||Y|| = c,
    then c = b M(Y) - J, J the alpha integral over [a,b) of g(r) =
    M(Y restricted E_r), alpha = L^1 restricted [a,b] (agreeing with
    L^1 restricted {r: r >= a} below b); g_i(b) = M(R_i) here. *)
Theorem federer_4_2_26_variation_identity m (Y:C m) (hY:reprC m Y)
    (a b:R) (c:R):
  RectIn K m Y->a<=b->(forall x,smooth_compact_carrier K x->a<u x<b)->
  is_measure_integral (@NormalisedCurrent.measure R h2 n m U hU Y hY)
    (real_total_integrand (fun x:UT=>u (set_val x))) c%:E->
  exists J:R,is_measure_integral (nu_layer_alpha a b)
      (real_total_integrand (left_half_open_integrand a b
        (fun r=>fine (M m (res u hLip m Y hY r)))))
      J%:E/\c=b*fine (M m Y)-J.
Proof.
move=>hYK hab hu hc.
pose mu:=@NormalisedCurrent.measure R h2 n m U hU Y hY.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU Y hY).
have hm:=distribution_representation_measure hBase.
have hr:=distribution_representation_radon hBase.
pose S:set UT:=set_val @^-1` smooth_compact_carrier K.
have hS:compact S.
  exact:(@set_type_compact_preimage XT U _ (smooth_compact_is_compact K)
    (smooth_compact_in_domain K)).
have hSnull:mu (~` S)=0.
  apply/eqP; rewrite eq_le measure_nonnegative ?andbT //.
  rewrite -(@current_radon_outside_support_null R h2 n m U hU Y hY).
  apply:(measure_mono hm)=>x hx hspt; apply:hx.
  exact:(rectifiable_current_support hYK hspt).
have hw:continuous ((fun x:UT=>u (set_val x)):UT->real_line_metric R).
  move=>x.
  exact (@continuous_comp UT XT (real_line_metric R) (fun z=>(set_val z:XT))
    u x (@set_type_val_continuous XT U x) (@hcont hLip (set_val x))).
have hwS x:S x->a<u (set_val x)<b by move=>hx; exact:hu.
have [J [hJ [hgb ->]]]:=nu_layer_formula hm hr hS hSnull hw hab hwS hc.
have hprof:nu_layer_profile mu (fun x:UT=>u (set_val x))=
    (fun r=>fine (M m (res u hLip m Y hY r))).
  apply:funext=>r; rewrite /nu_layer_profile.
  by rewrite (@current_measurable_restriction_mass R h2 n m U hU Y hY).
exists J; rewrite -hprof; split=>//.
rewrite hgb (@current_represented_mass_total R h2 n m U hU Y hY).
by [].
Qed.

End NuVariationIdentity.
