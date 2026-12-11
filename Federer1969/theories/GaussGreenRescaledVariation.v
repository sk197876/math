(** Federer (1969), 4.5.6, pp. 478–479. The rescaled boundary of a
    characteristic current has uniformly bounded mass on each
    fixed ball at every point of finite upper boundary density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness
  EuclideanAdditiveGroup CurrentSpaces CurrentDomain CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentAmbientVariation CurrentTranslations
  CurrentDilation
  MeasurePushforward MeasureScaleIntegral MetricClosedBalls MetricDensities
  GaussGreenTranslatedVariation GaussGreenVariationRescaleBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenRescaledVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n F hF j).
Local Notation rep := (@is_integration_representable_current R h2 n j F hF).
Local Notation ambient T hT := (@current_ambient_variation R h2 n j T hT).
Variable a : X.
Local Notation tau := (@euclidean_translation R n (-a)).
Local Notation shift := (@current_translation_pushforward R h2 n j (-a)).
Local Notation rescale r hr T := (@current_dilation R h2 n j r hr (shift T)).

(** Source for [gauss_green_rescaled_closed_ball_preimage]: the
    fixed centered ball corresponds to the shrinking ball at a in
    the deformation of Federer 4.5.6, pp. 478–479. *)
Lemma gauss_green_rescaled_closed_ball_preimage r (hr : 0 < r) s :
  tau @^-1` ((@current_dilation_map R n r) @^-1` (@metric_closed_ball R XT
    (0%R:R_n R n) s)) =
    @metric_closed_ball R XT a (s/r).
Proof.
apply: funext=> x; apply: propext.
change ((NX (0 - @current_dilation_map R n r (tau x)) <= s) <->
    (NX (a-x) <= s/r)).
rewrite current_dilation_mapE /euclidean_translation sub0r inner_normN
  inner_normZ
  (ger0_norm (ltW hr)) addrC -[a-x]opprB inner_normN.
by rewrite (ler_pdivlMr _ _ hr) mulrC.
Qed.

(** Source for [gauss_green_rescaled_variation_bound]: the exterior
    Jacobian of the rescaling obeys the exact degree j power, by 4.2.8,
    in the boundary compactness argument of 4.5.6, p. 479. *)
Lemma gauss_green_rescaled_variation_bound (T : C) (hT : rep T)
    r (hr : 0 < r) (hS : rep (rescale r hr T)) s :
  (ambient _ hS (@metric_closed_ball R XT (0%R:R_n R n) s) <=
    ((r ^+ j)%:E * ambient T hT (@metric_closed_ball R XT a (s/r))))%E.
Proof.
have hShift := @gauss_green_translated_representable R h2 n j (-a) T hT.
rewrite /current_ambient_variation (@federer_4_2_8 R h2 n j r hr (shift T)
  hShift hS).
rewrite /measure_pushforward /measure_scale.
have h := @gauss_green_translated_variation_bound R h2 n j (-a) T hT hShift
  ((@current_dilation_map R n r) @^-1` (@metric_closed_ball R XT (0%R:R_n R n)
    s)).
rewrite gauss_green_rescaled_closed_ball_preimage // in h.
apply: lee_wpmul2l _ h.
by rewrite lee_fin exprn_ge0 ?ltW.
Qed.

(** Source for [gauss_green_rescaled_variation_uniform]: the uniform
    finite boundary-mass bound needed for the blow-up compactness of
    Federer 4.5.6, p. 479. *)
Theorem gauss_green_rescaled_variation_uniform (T : C) (hT : rep T) s :
  0 < s -> (@upper_metric_density R XT j (ambient T hT) a < +oo)%E ->
  exists d c : R, (0 < d /\ 0 < c) /\ forall r (hr : 0 < r), d < r ->
    forall hS : rep (rescale r hr T),
      (ambient _ hS (@metric_closed_ball R XT (0%R:R_n R n) s) <= c%:E)%E.
Proof.
move=> hs hD.
have [d [c [hPos hb]]] := @gauss_green_rescaled_ball_variation_bound R XT j
  (ambient T hT) a s (@current_ambient_variation_laws R h2 n j T hT).1 hs hD.
exists d, c; split; first exact hPos.
move=> r hr hd hS.
exact: le_trans (@gauss_green_rescaled_variation_bound T hT r hr hS s) (hb r
  hd).
Qed.
End GaussGreenRescaledVariation.
