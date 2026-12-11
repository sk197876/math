(** Federer (1969), 4.2.26, pp. 430–432. The variation
    of an actual positive multiple is the same multiple
    of the ordinary variation, on every ambient subset. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology functions.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP
  NormOpenDomainLaws NormBoundedLinearTopology NormOpenTopology InnerNorm
  HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentCompactOpenAmbientVariation CurrentOpenRestrictionMass
  CurrentOpenRestrictionVariation CurrentVariationSubadditive
  CurrentFiniteMassHomogeneity
  CurrentDomain CurrentOpenRestriction CurrentWholeSupportClosed
  NormalisedCurrentSealed MeasureUP MeasureBasic MeasurePushforward
  RadonMeasureUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuRepresentativeVariationScale.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation Rep := (@is_integration_representable_current R h2 n m Full
  hFull).
Local Notation Var S hS := (@CurrentOpenAmbientVariation.value R h2 n m Full
  hFull S hS).

(** Source for [nu_representative_variation_positive_scale]:
    the coefficient comparison for odd nu on p. 432, by
    linear restriction on open sets, the ordinary mass
    identity of 4.1.7, p. 358, and outer regularity. *)
Lemma nu_representative_variation_positive_scale (Q : C) (c : R)
    (hQ : Rep Q) (hS : Rep (c *: Q)) :
  0 < c -> (M Q < +oo)%E -> @compact XT (spt Q) ->
  @compact XT (spt (c *: Q)) ->
  forall A : set XT, Var (c *: Q) hS A = (c%:E * Var Q hQ A)%E.
Proof.
move=> hc hFin hQSupp hSSupp A.
have hmQ := @current_open_ambient_variation_measure R h2 n m Full hFull Q hQ.
have hmS := @current_open_ambient_variation_measure R h2 n m Full hFull (c *:
  Q) hS.
have hrQ := @current_compact_open_ambient_variation_radon R h2 n m Full hFull
  Q hQ hQSupp.
have hrS := @current_compact_open_ambient_variation_radon R h2 n m Full hFull
  (c *: Q) hS hSSupp.
have eOpen (W : set XT) : open W ->
    Var (c *: Q) hS W = (c%:E * Var Q hQ W)%E.
  move=> hW.
  have hWI x : W x -> norm_domain_interior NX W x.
    move=> hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).2.
    by move: hW; rewrite openE; exact: (fun h => h x hx).
  pose hWF : W `<=` Full := fun _ _ => I.
  pose rest := @current_open_restriction R h2 n m W Full hWI hFull hWF.
  have hRF : (@CurrentMass.value R h2 n m W hWI (rest Q) < +oo)%E.
    exact: le_lt_trans (@current_open_restriction_mass_bound R h2 n m W Full
      hWI hFull hWF Q) hFin.
  have eRestr : rest (c *: Q) = c *: rest Q.
    exact: Bilinear.linZ (hom_linear rest) c Q.
  rewrite !current_open_ambient_variation_actual /measure_pushforward
    -(@current_variation_open_restriction_mass R h2 n m Full hFull W hWI hWF
      (c *: Q) hS)
    -(@current_variation_open_restriction_mass R h2 n m Full hFull W hWI hWF
  Q hQ).
  change (@CurrentMass.value R h2 n m W hWI (rest (c *: Q)) =
    (c%:E * @CurrentMass.value R h2 n m W hWI (rest Q))%E).
  rewrite eRestr (@current_finite_mass_homogeneous R h2 n m W hWI (rest Q) c
  hRF).
  by rewrite ger0_norm ?ltW.
apply/eqP; rewrite eq_le; apply/andP; split.
- rewrite -(lee_pdivrMl _ _ hc).
  apply: (radon_outer_greatest hrQ) => W hW hAW.
  rewrite (lee_pdivrMl _ _ hc) -(eOpen W hW).
  exact (@measure_mono R XT (Var (c *: Q) hS) hmS A W hAW).
apply: (radon_outer_greatest hrS) => W hW hAW.
rewrite (eOpen W hW).
apply: lee_wpmul2l.
  by rewrite lee_fin ltW.
exact (@measure_mono R XT (Var Q hQ) hmQ A W hAW).
Qed.
End NuRepresentativeVariationScale.
