(** Federer (1969), 4.3.17(1), p. 457. The affine isometric
    model acts by Hausdorff measure on its whole plane and
    the transported Euclidean coordinate orientation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import
  Hom GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormClassOneUP
  NormDifferentialArithmetic NormDifferentialLinear NormFiniteLinearBound
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates
  ExteriorGrading FiniteExteriorPowers ExteriorMaps AlternatingPairing
  CurrentSpaces CurrentDomain CurrentMapDifferential
  CurrentIntegrationCriterion CurrentPushforwardIntegralAction
  CurrentImageDensityPairing EuclideanFundamentalCurrent
  EuclideanFundamentalCurrentVariation CurrentDensityAction
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue
  NormalisedCurrentSealed DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP HausdorffMeasure
  HausdorffIsometricEmbedding CurrentTangentAffineModel MeasureAlmostUP
  MeasureAlmostBasic MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureIntegralGraphEquivalence
  MeasurePushforward PartialFunctionUP PartialFunctionPrecomposition
  SummableRealFunctionUP InjectivePushforwardIntegral CovariantMeasureImage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentAffineIsometricAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation IT i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation UT := (current_domain R m (Full m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R (IT n) m).
Local Notation E := (@euclidean_fundamental_current R h2 m).
Local Notation top := (e_lambda (@coordinate_basis R m) (ord_tuple m)).
Variables (i : Hom (X m) (X n)) (j : Hom (X n) (X m)).
Hypothesis hi : cancel i j.
Hypothesis hIso : forall x y, NX n (i x - i y) = NX m (x - y).
Variable b : X n.
Local Notation f := (fun x : X m => b + i x).
Local Notation g := (fun y : X n => j (y - b)).
Local Notation U := (f @` (Full m)).
Local Notation w := (exterior_power_map (hom_as_linear i) m top).
Local Notation S := (@current_tangent_affine_model R h2 n m i j hi b).

(** Source for [current_tangent_affine_isometric_variation]:
    The original Hausdorff invariant embedding law of 2.10.11, p. 176,
    identifies the actual affine plane measure. *)
Local Lemma current_tangent_affine_isometric_variation :
  measure_pushforward f Leb = measure_restrict H U.
Proof.
have hCancel : cancel f g.
  move=> x; change (j (b + i x - b) = x).
  by rewrite (addrC b (i x)) addrK (hi x).
have hDist x y : mdist (f x : IT n) (f y : IT n) =
    mdist (x : IT m) (y : IT m).
  rewrite !inner_metric_distanceE opprD addrACA subrr add0r.
  exact: hIso.
apply: funext=> A.
rewrite /measure_pushforward /measure_restrict.
have e : f @` (f @^-1` A) = U `&` A.
  apply/seteqP; split=> y.
  - move=> [x hx <-]; split; first by exists x.
    exact hx.
  move=> [[x _ <-] hx]; by exists x.
rewrite -e (@hausdorff_isometric_embedding_invariance R (IT m) (IT n)
  f g hCancel hDist m (f @^-1` A)).
exact: (esym (@euclidean_hausdorff_spherical_lebesgue R m (f @^-1` A)).1).
Qed.

(** Source for [current_tangent_affine_image_action]: the actual
    full affine-model action from 4.1.7, p. 359, used for the
    limiting plane in 4.3.17(1), p. 457. *)
Theorem current_tangent_affine_image_action :
  @is_current_density_action R h2 n m (measure_pushforward f Leb)
    (fun _ => w) S.
Proof.
move=> phi.
pose hE := @euclidean_fundamental_current_representable R h2 m.
pose mu := @NormalisedCurrent.measure R h2 m m (Full m) (hFull m) E hE.
pose xi := @NormalisedCurrent.auxiliary_density R h2 m m
  (Full m) (hFull m) E hE.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 m m (Full m) (hFull m) E hE)).
pose F y := pairing w (@current_test_value R h2 n (Full n) (hFull n) m phi y).
pose J := @current_value R h2 n (Full n) (hFull n) m S phi.
have hB : norm_bounded_linear (NX m) (NX n) i :=
  @norm_finite_linear_bounded R (X m) (X n) (NX m) (NX n)
    (hNX m) (hNX n) m (@coordinate_basis R m) (@coordinate_basisP R m) i.
have hD x : @current_map_differential R m n (Full m) f x = i.
  apply: current_map_differential_unique.
  have hI := @norm_differential_linear R (X m) (X n) (NX m) (NX n)
    (hNX m) (hNX n) (Full m) x i (hFull m x Logic.I) hB.
  have hConst := @norm_differential_constant R (X m) (X n) (NX m) (NX n)
    (hNX m) (hNX n) (Full m) x b (hFull m x Logic.I).
  have hSum := @norm_differential_add R (X m) (X n) (NX m) (NX n)
    (hNX n) (Full m) (fun _ => b) i x 0 i hConst hI.
  by rewrite add0r in hSum.
have hPush := @current_pushforward_original_integral_action R h2 m n m
  (Full m) (Full n) (hFull m) (hFull n) E hE f (fun _ _ => Logic.I)
  (@current_tangent_affine_model_smooth R n m i b)
  (@current_tangent_affine_model_proper R h2 n m i j hi E b) phi.
have hI : is_measure_integral mu
    (real_total_integrand (fun x : UT => F (f (set_val x)))) J%:E.
  apply: (@measure_integral_almost_equal R UT mu hm _ _ _ hPush).
  apply: (measure_almost_everywhere_mono hm _
    (@euclidean_fundamental_current_auxiliary_constant R h2 m hE))=> x hx.
  exists (F (f (set_val x)))%:E; split.
  - apply/real_total_integrand_graph.
    by rewrite /F /current_image_density hD hx.
  exact/real_total_integrand_graph.
have hVal : injective (@set_val (X m) (Full m)).
  move=> x y; exact: val_inj.
have hPre : is_measure_integral mu
    (partial_function_precompose set_val
      (real_total_integrand (fun x => F (f x)))) J%:E.
  apply: (measure_integral_graph_equivalent _ hI)=> x z.
  by rewrite precompose_total_integrand_graph real_total_integrand_graph.
have hLeb := (@injective_pushforward_integral_iff R UT (X m) mu hm
  set_val (real_total_integrand (fun x => F (f x))) hVal J%:E).1 hPre.
rewrite (@euclidean_fundamental_current_variation_ambient R h2 m hE) in hLeb.
have hInj : injective f.
  apply: (can_inj (g := g))=> x; change (j (b + i x - b) = x).
  by rewrite (addrC b (i x)) addrK (hi x).
have hF : is_measure_integral Leb
    (partial_function_precompose f (real_total_integrand F)) J%:E.
  apply: (measure_integral_graph_equivalent _ hLeb)=> x z.
  by rewrite precompose_total_integrand_graph real_total_integrand_graph.
have h := (@injective_pushforward_integral_iff R (X m) (X n) Leb
  (euclidean_lebesgue_is_measure R m) f (real_total_integrand F)
  hInj J%:E).1 hF.
exact h.
Qed.

(** Source for [current_tangent_affine_isometric_action]: the
    whole affine plane in Federer 4.3.17(1), p. 457, is exactly
    its Hausdorff measure with the original constant orientation. *)
Theorem current_tangent_affine_isometric_action :
  @is_current_density_action R h2 n m (measure_restrict H U) (fun _ => w) S.
Proof.
rewrite -current_tangent_affine_isometric_variation.
exact: current_tangent_affine_image_action.
Qed.
End CurrentTangentAffineIsometricAction.
