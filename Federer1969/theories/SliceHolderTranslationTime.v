(** Federer (1969), 4.3.10, p. 447: for parallel
    translates of the map, the weighted variation measure
    from 4.3.9(3) is the time integral of the pushed
    variation on the moving target ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanAdditiveGroup
  SmoothCompactSet CurrentSpaces CurrentMassSealed CurrentDomain
  CurrentIntegrationCriterion CurrentFiniteMassRepresentation NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  FlatCurrentsUP LipschitzUP OpenLocalLipschitzCompact NormClassZeroTopology
  LipschitzBasic MetricLocalLipschitzComposition CurrentAffineHomotopySealed
  CurrentHomotopyUP CurrentCartesianDomainMapsSealed CurrentCartesianDomainMapsLaws
  CurrentHomotopyTimePartialIntegral
  RealMetricBackground MetricClosedBalls LebesgueScalarMeasure
  MeasureUP MeasureBasic MeasurePushforward MeasureIntegralUP MeasureSubsetIntegral
  MeasureSubsetConstantIntegral MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  BorelRegularMeasureUP RadonBorelRegularity TopologicalBorel ContinuousBorelPreimages
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  ParameterizedIntegral ParameterizedIntegralUP PartialFunctionPrecomposition
  PartialFunctionSourceImage PartialProductSections SummableRealFunctionUP
  SliceTimeProducts SliceTimeProductMeasures SliceTimeAffineMeasure SliceHolderTranslation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceHolderTranslationTime.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n m j : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation A := (@current_homotopy_time_domain R setT).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation V := (@current_homotopy_product_domain R N setT U).
Local Notation TT := (current_domain R 1 A).
Local Notation UT := (current_domain R N U).
Local Notation CT := (current_domain R N.+1 V).
Local Notation join := (@CartesianCurrentDomain.join R 1 N A U).
Local Notation q := (@euclidean_last_block_map R 1 N).
Local Notation s t := (@euclidean_one_project R (set_val t)).
Local Notation I := ([set t : real_line_metric R | t \in `[(0:R),1]]).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation B y r := (@metric_closed_ball R [the metricType R of YT] y r).
Variable K : smooth_compact_set hNX U.
Variable S : @current_space R h2 N U hU m.
Hypothesis hS : @is_flat_current_supported_in R h2 N m U hU K S.
Hypothesis hFin : (@CurrentMass.value R h2 N m U hU S < +oo)%E.
Local Notation hSRep := (@current_finite_mass_representation R h2 N m U hU S hFin).
Local Notation variation := (@NormalisedCurrent.measure R h2 N m U hU S hSRep).
Local Notation hRep := (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N m U hU S hSRep)).
Local Notation hVar := (distribution_representation_measure hRep).
Local Notation hrVar := (distribution_representation_radon hRep).
Variables (f : X -> Y) (d : Y).
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Local Notation tau := (@euclidean_translation R n d).
Local Notation g := (fun x : X => tau (f x)).
Local Notation hg := (@metric_local_lipschitz_composition R XT YT YT U setT
  f tau (fun _ _ => Logic.I) hf (@slice_holder_translation_local R n d)).
Local Notation h := (@CurrentAffineHomotopy.value R N n f g).
Variable L : R.
Hypothesis hL : 0 <= L.
Local Notation D := (NY d * L ^+ j).
Local Notation pushed := (measure_pushforward (fun x : UT => (f (set_val x) : YT)) variation).
Local Notation Mu := (@slice_time_affine_measure R h2 N n m j U hU S hFin f g L).

(** Source for [slice_holder_translation_time_integral]: the first
    target measure integral of Federer 4.3.10, p. 447. On the
    affine homotopy from 4.3.9(3), pp. 445–446, compute the
    time derivative and use the image measure of 2.4.18(1), p. 90. *)
Lemma slice_holder_translation_time_integral (y : YT) (r : R) :
  is_measure_subset_integral L1 I (partial_function_total
    (fun t : real_line_metric R => (D%:E * pushed (B ((y-t*:d)%R) r))%E)) (Mu (B y r)).
Proof.
have hBall (c : YT) : @borel_set YT (B c r) :=
  @closed_borel_set YT _ (@metric_closed_ball_closed R YT c r).
have hTime := @slice_time_affine_measure_fubini R h2 N n m j U hU S hFin
  f g hf hg L hL (B y r) (hBall y).
have hD : 0 <= D := mulr_ge0 (inner_norm_nonnegative (@euclidean_inner_productP R n) d)
  (exprn_ge0 j hL).
have hfc := @norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY U f hU hf.
have hfU := @norm_class_zero_restriction_continuous R X Y NX NY hNX hNY U f hfc.
pose J t := (D%:E * pushed (B ((y-t*:d)%R) r))%E.
pose W t := [set x : UT | B (y-t*:d) r (f (set_val x))].
have hFub t : is_measure_subset_integral variation (W t)
    (partial_function_total (fun _ : UT => (D%:E : extended_real_line R))) (J t).
  have hW : measure_measurable variation (W t).
    apply: (borel_regular_borel_measurable hVar (radon_borel_regular hVar hrVar)).
    exact: (@continuous_borel_preimage UT YT (fun x => f (set_val x)) hfU _
      (hBall (y-t*:d)%R)).
  by apply: measure_nonnegative_constant_subset_integral; [exact: hVar|exact: hW|rewrite lee_fin].
have hAff (t : TT) (x : UT) :
    h (set_val (join (t,x))) = f (set_val x) + s t *: d.
  have e := euclidean_one_projectK (set_val t).
  rewrite current_cartesian_domain_join_value -{1}e CurrentAffineHomotopy.laws.
  rewrite /g /tau /euclidean_translation (addrC d (f (set_val x))) scalerDr addrA.
  by rewrite -scalerDl subrK scale1r.
have hConst (w : CT) : NY (g (q (set_val w)) - f (q (set_val w))) * L ^+ j = D.
  by rewrite /g /tau /euclidean_translation addrK.
have hShift (t : TT) (x : UT) :
    B y r (h (set_val (join (t,x)))) <-> W (s t) x.
  rewrite hAff /W.
  change (is_true (mdist (y : YT) (f (set_val x)+s t*:d) <= r) <->
    is_true (mdist (y-s t*:d : YT) (f (set_val x)) <= r)).
  by rewrite !real_norm_metric_distanceE opprD addrA addrAC.
pose Weight := real_total_integrand (fun w : CT =>
  if pselect (B y r (h (set_val w))) then
    NY (g (q (set_val w)) - f (q (set_val w))) * L ^+ j else 0).
pose prof := partial_product_vertical_section (partial_function_precompose join Weight).
pose Out := @slice_time_iterated_scalar_integrand R h2 N m U hU S hSRep Weight.
change (is_measure_subset_integral L1 I Out (Mu (B y r))) in hTime.
rewrite /is_measure_subset_integral.
apply: (measure_integral_graph_equivalent _ hTime)=> t z.
case: (pselect (I t))=> ht.
  rewrite (@partial_function_zero_extension_on _ _ 0%E I Out t z ht)
    (@partial_function_zero_extension_on _ _ 0%E I (partial_function_total J) t z ht).
  2: { by rewrite (@partial_function_zero_extension_off _ _ 0%E I Out t z ht)
       (@partial_function_zero_extension_off _ _ 0%E I (partial_function_total J) t z ht). }
pose t' : TT := exist _ (@euclidean_one_embed R t) (introT (asboolP _) Logic.I).
have ht' : s t' = t := euclidean_one_embedK t.
have hOut : partial_function_graph Out t z <-> is_measure_integral variation (prof t') z.
  rewrite -ht' /Out /slice_time_iterated_scalar_integrand /current_homotopy_scalar_time_integrand.
  apply: iff_trans _ (@parameterized_integral_specification _ _ _ variation prof t' z).
  exact: (@partial_function_source_image_cancel TT (real_line_metric R)
    (extended_real_line R) (fun u => s u) (@current_homotopy_time_project_injective R setT)
    (parameterized_integral variation prof) t' z).
have hEq := hFub (s t').
have hVal : is_measure_integral variation (prof t') (J (s t')).
  apply: (measure_integral_graph_equivalent _ hEq)=> x b.
  change (partial_function_graph (partial_function_zero_extension (0:extended_real_line R) (W (s t'))
      (partial_function_total (fun _ : UT => (D%:E : extended_real_line R)))) x b <->
    partial_function_graph (real_total_integrand (fun _ : UT =>
      if pselect (B y r (h (set_val (join (t',x))))) then
        NY (g (q (set_val (join (t',x))))-f (q (set_val (join (t',x))))) * L^+j else 0)) x b).
  rewrite hConst real_total_integrand_graph.
  case: pselect=> hx.
  - have hWx := (hShift t' x).1 hx.
    by apply: (@partial_function_zero_extension_on _ _ 0%E (W (s t')) _ x b hWx).
  - have hWx : ~ W (s t') x by move=> hWx; exact: hx ((hShift t' x).2 hWx).
    rewrite (@partial_function_zero_extension_off _ _ 0%E (W (s t')) _ x b hWx).
    change (b = (0:R)%:E <-> (0:R)%:E = b).
    split; exact: esym.
rewrite ht' in hVal.
rewrite hOut.
change (is_measure_integral variation (prof t') z <-> J t = z).
split; first by move=> hz; exact: measure_integral_unique hVal hz.
by move=> <-.
Qed.
End SliceHolderTranslationTime.
