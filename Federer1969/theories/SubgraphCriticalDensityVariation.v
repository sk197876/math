(** Federer (1969), 4.5.15, p. 511. The variation of each
    represented density on an ambient set is its original
    Lebesgue mass integral, by 4.1.7, p. 358. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormOpenDomainLaws ExteriorGrading
  CurrentDomain CurrentSpaces CurrentCoefficientNorms CurrentDensityUP CurrentOpenDensityActionUP
  CurrentLebesgueDensityOpenRestriction CurrentOpenRestrictionIdentity
  CurrentIntegrationCriterion CurrentRepresentedDensityVariation CurrentDensityNormMeasurable
  CurrentWeakDensityScale DistributionIntegralFieldUP DistributionIntegrationRepresentationUP
  OpenCurrentDensityUP NormalisedCurrentSealed CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws NormalTopCoefficient EuclideanLebesgueDimensions
  EuclideanFullDomainMeasure MeasureUP MeasureSubsetIntegral MeasureIntegralUP MeasureDensityUP
  MeasureDensity DensityCharacteristicIntegral MeasurePushforward PartialFunctionUP PartialFunctionPrecomposition
  PartialFunctionExtensionality CovariantMeasureImage InjectiveSubsetIntegralTransport MeasureIntegralGraphEquivalence
  PushforwardMeasurabilityTransfer
  RealSubsetIntegralGraph SummableRealFunctionUP RealTotalCharacteristicBounds SmoothCompactSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalDensityVariation.
Variables (R : realType) (h2 : (1+1 : R) != 0) (n m : nat).
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation E := (real_norm_metric_space hN).
Local Notation U := (current_domain R n (fun _=>True)).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV m).
Local Notation rep := (@is_integration_representable_current R h2 n m setT hV).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation mu := (@euclidean_full_domain_measure R n).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation V := (exterior_power X m).

(** Source for [subgraph_critical_negated_density_integrable]:
    negating the density changes no local mass in Federer
    4.1.7, p. 358. This accounts for the boundary sign in the
    example of 4.5.15, p. 511. *)
Lemma subgraph_critical_negated_density_integrable (w : X -> V) :
  @is_locally_integrable_current_density R h2 n m Leb w ->
  @is_locally_integrable_current_density R h2 n m Leb (fun x => -w x).
Proof.
move=> hw; constructor.
- have hMeas := @current_weak_density_scale_measurable R h2 n m X Leb hLeb w (-1)
    (integrable_dual_field_weak_measurable hw).
  by rewrite (funext (fun x : X => scaleN1r (w x))) in hMeas.
- move=> K; have [a ha] := integrable_dual_field_local_norm hw K.
  exists a; rewrite (_ : (fun x : X => if pselect (smooth_compact_carrier K x)
      then VN (-w x) else 0) = (fun x : X => if pselect (smooth_compact_carrier K x)
      then VN (w x) else 0)); first exact: ha.
  by apply: funext=> x; rewrite (real_seminorm_negate hVN.1).
Qed.

(** Source for [subgraph_critical_density_variation_integral]:
    the variation formula of Federer 4.1.7, p. 358, on the full
    ambient space, applied to the two terms in 4.5.15, p. 511. *)
Lemma subgraph_critical_density_variation_integral (w : X -> V) (P : C) :
  @is_locally_integrable_current_density R h2 n m Leb w ->
  @is_open_current_density_action R h2 n m setT hV Leb w P ->
  exists hP : rep P, forall A : set E, measure_measurable Leb A ->
    is_measure_subset_integral Leb A (real_total_integrand (fun x => VN (w x)))
      (@CurrentOpenAmbientVariation.value R h2 n m setT hV P hP A).
Proof.
move=> hField hAct.
have hR : @is_current_integration_representation R h2 n m setT hV P mu
    (fun x : U => w (set_val x)).
  move: P hAct.
  have eV : hV = hFull by exact: Prop_irrelevance.
  rewrite eV=> Q hQ.
  have h := @current_lebesgue_density_open_action R h2 n m setT hFull w hField Q hQ.
  by rewrite current_open_restriction_identity in h.
have hP : rep P by exists mu, (fun x : U => w (set_val x)).
exists hP=> A hA.
pose D (x : E) := VN (w x).
pose DU (x : U) := D (set_val x).
pose W := measure_with_density mu (real_total_integrand DU).
have hMu := distribution_representation_measure hR.
have hFieldU : @is_locally_integrable_open_current_density R h2 n m setT mu
    (fun x : U => w (set_val x)).
  exact: (conj (distribution_representation_weak_measurable hR)
    (distribution_representation_compact_norm hR)).
have hVar := @current_represented_original_variation R h2 n m setT hV mu hMu
  (distribution_representation_radon hR) (fun x : U => w (set_val x)) hFieldU P hR hP.
have hVal : injective (@set_val E setT) by move=> x y; exact: val_inj.
have hPre : measure_measurable mu (set_val @^-1` A).
  apply: (@measure_pushforward_preimage_measurable R U E set_val mu A hVal).
  by rewrite euclidean_full_domain_measure_ambient.
have hMeas := @current_density_mass_measurable R h2 n m U mu hMu
  (fun x : U => w (set_val x)) (distribution_representation_weak_measurable hR).
have hPos := @real_total_nonnegative_almost R U mu hMu DU
  (fun x => real_seminorm_nonnegative hVN.1 (w (set_val x))).
have hI := measurable_density_subset_integral hMu (measure_with_density_laws mu _) hPos hMeas hPre.
have hTrans := @injective_image_subset_integral_iff R U E mu Leb hMu
  set_val A (real_total_integrand D) (W (set_val @^-1` A)) hVal
  (@euclidean_full_domain_measure_ambient R n).
have eD : partial_function_precompose (@set_val E setT) (real_total_integrand D) =
    real_total_integrand DU.
  apply: partial_function_graph_extensionality=> x a; exact: precompose_total_integrand_graph.
rewrite eD in hTrans.
rewrite current_open_ambient_variation_actual hVar /measure_pushforward.
exact: (hTrans.2 hI).
Qed.
End SubgraphCriticalDensityVariation.
