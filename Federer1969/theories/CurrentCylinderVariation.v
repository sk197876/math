(** Federer (1969), 4.3.15, p. 455. The actual variation
    of a cylinder is invariant under every axial translation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct EuclideanAdditiveGroup
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  ExteriorGrading ExteriorMaps ExteriorMapScaling CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion CurrentTranslations CurrentMapDifferential
  CurrentImageDensityPairing CurrentPushforwardWeight CurrentPushforwardVariation
  CurrentVariationCongruence CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentOrientedCylinder NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP RadonBorelRegularity RadonMeasureUP
  BorelRegularMeasureUP RegularMeasureUP
  MeasureDensity MeasurePushforward NonnegativeDensitySetUpperBound RealFiniteDensityIntegral
  SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation M := (real_norm_metric_space hN).
Local Notation U := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU j).
Local Notation Rep := (@is_integration_representable_current R h2 n j U hU).
Local Notation G T hT := (@CurrentOpenAmbientVariation.value R h2 n j U hU T hT).
Variable u : X.
Variable (T : C) (hT : Rep T).
Hypothesis hCyl : @is_oriented_current_cylinder R h2 n j u T.
Local Notation tau t := (@euclidean_translation R n (t*:u)).
Local Notation Push t := (@current_translation_pushforward R h2 n j (t*:u) T).
Local Notation image := (fun (x : X) (_ : U x) => Logic.I).
Local Notation Id := (hom_of_linear (@linear_id R X)).
Local Notation mu := (@NormalisedCurrent.measure R h2 n j U hU T hT).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 n j U hU T hT).
Local Notation hNormal := (@NormalisedCurrent.laws R h2 n j U hU T hT).
Local Notation VN := (@current_vector_mass R h2 n j).

(** The variation inequality of Federer 4.1.7, p. 359,
    gives nonincrease under each translation in 4.3.15,
    p. 455, since its derivative is the identity. *)
Local Lemma cylinder_translation_variation_bound t (B : set X) :
  (G T hT B <= G T hT ((tau t) @^-1` B))%E.
Proof.
have hPush : Rep (Push t) by rewrite hCyl.2.
have hEq := @current_variation_current_congruence R h2 n j U hU
  (Push t) T hPush hT (hCyl.2 t).
have hBound := @current_pushforward_weighted_variation_bound R h2 n n j
  U U hU hU T hT (tau t) image (@current_translation_smooth R n (t*:u))
  (@current_translation_proper R h2 n j (t*:u) T) hPush (@set_val M U @^-1` B).
rewrite hEq /current_pushforward_weight /measure_pushforward in hBound.
pose k z := VN (@current_image_density R n n j U (tau t) xi z).
pose A := @set_val M U @^-1` ((tau t) @^-1` B).
have hk : forall z : UT, k z <= 1.
  move=> z; rewrite /k /current_image_density
    (@current_map_differential_unique R n n U (tau t) (set_val z) Id
      (@current_translation_differential R n (t*:u) (set_val z))).
  rewrite (@exterior_power_map_ext R X X (hom_as_linear Id) (@linear_id R X)
    (fun v => erefl v) j (xi z)) exterior_power_map_identity.
  exact: (normalised_distribution_density_unit_bound hNormal z).
have hRep := normalised_distribution_representation_laws hNormal.
have hm := distribution_representation_measure hRep.
have hRad := distribution_representation_radon hRep.
have hReg := @borel_regular_is_regular R UT mu hm (radon_borel_regular hm hRad).
have hD := @real_finite_density_total_laws R UT mu
  (measure_with_density mu (real_total_integrand k)) k (measure_with_density_laws mu _).
have hWeightPoint z (_ : A z) : ((k z)%:E <= 1%:E)%E.
  by rewrite lee_fin; exact: hk z.
have hWeight := @nonnegative_density_set_upper_bound R UT mu
  (measure_with_density mu (real_total_integrand k)) hm
  (fun z => (k z)%:E) A 1 hReg hD ltr01 hWeightPoint.
rewrite mul1e in hWeight.
rewrite !current_open_ambient_variation_actual /measure_pushforward.
exact: (le_trans hBound hWeight).
Qed.

(** Source for [current_cylinder_translation_variation]: the
    invariance used in Federer 4.3.15, p. 455, follows by
    applying the image bound of 4.1.7, p. 359, in both
    directions of each translation. *)
Theorem current_cylinder_translation_variation t (B : set X) :
  G T hT ((tau t) @` B) = G T hT B.
Proof.
have hPre : (tau t) @^-1` ((tau t) @` B) = B.
  apply/seteqP; split; last by move=> x hx; exists x.
  move=> x [y hy he].
  have e : y = x.
    have he0 := congr1 (fun z : X => z-t*:u) he.
    by move: he0; rewrite /euclidean_translation !(addrC (t*:u)) !addrK.
  by rewrite -e.
have hIm : (tau (-t)) @^-1` B = (tau t) @` B.
  have e x : tau (-t) (tau t x) = x.
    by rewrite /euclidean_translation scaleNr addrA addNr add0r.
  have e' x : tau t (tau (-t) x) = x.
    by rewrite /euclidean_translation scaleNr addrA addrN add0r.
  apply/seteqP; split.
  - move=> x hx; exists (tau (-t) x); first exact hx.
    exact: e'.
  move=> x [y hy <-]; change (B (tau (-t) (tau t y))).
  by rewrite e.
apply/eqP; rewrite eq_le; apply/andP; split.
- by have h := cylinder_translation_variation_bound t ((tau t) @` B);
    rewrite hPre in h.
by have h := cylinder_translation_variation_bound (-t) B; rewrite hIm in h.
Qed.
End CurrentCylinderVariation.
