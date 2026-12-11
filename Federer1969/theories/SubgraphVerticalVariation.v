(** Federer (1969), 4.5.9, p. 487. For a locally Lipschitz subgraph,
    the variation of the last-coordinate contraction is bounded by
    the graph image of the variation of the base boundary. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteExteriorPowers ExteriorMaps ExteriorGrading AlternatingPairing
  OneCovectorInterior CurrentDomain CurrentSpaces CurrentCoefficientNorms
  CurrentDensityNormMeasurable CurrentDualNorm CurrentContraction
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentAmbientVariation CurrentBoundary NormOpenDomainLaws NormDifferentialUP
  CurrentIntegrationCriterion CurrentWeakSequenceLimit
  CurrentWeakCompactTestBounds RealFunctionalNormUP
  DistributionIntegralFieldUP LipschitzUP EuclideanFullDomainMeasure
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner
  EuclideanRadonNormPresentation MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureDensity MeasurePushforward MeasureIntegralUP MeasureIntegralComparison
  MeasureBijectionCoordinateTransport
  MeasureIntegralGraphEquivalence SummableRealFunctionUP
  NormalisedCurrentSealed RadonMeasureUP RadonCompactScalarIntegral
  RadonWeightedPushforwardIntegral CompactSupportFunctionUP FunctionLatticeUP
  MapSliceMassBound NormalTopSlab NormalTopSlabForm NormalTopForms
  NormalTopCoefficient SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphGraphMap SubgraphGraphOrientation
  SubgraphGraphRadon SubgraphVerticalContraction SubgraphVerticalMass
  SubgraphVerticalDensityFunction SubgraphBaseBoundaryVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphVerticalVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation D := (@current_test_space R h2 (n + 1) setT hU d).
Local Notation tv := (@current_test_value R h2 (n + 1) setT hU d).
Local Notation cv := (@current_value R h2 (n + 1) setT hU d).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation p := (@normal_top_projection R n).
Local Notation last := (@normal_top_last_covector R n).
Local Notation alpha := (@normal_top_last_form R h2 n).
Local Notation massZ := (@current_vector_mass R h2 n d).
Local Notation massX := (@current_vector_mass R h2 (n + 1) d).
Local Notation AN := (@current_form_comass R h2 (n + 1) d).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation Q := (@current_contraction R h2 (n + 1) 1 d setT hU alpha S).
Local Notation g := (subgraph_graph_map f).
Local Notation lift := (fun x : EZ => @euclidean_full_domain_point R (n + 1)
  (g x)).
Local Notation rho x := (positive_one_covector_interior h2
  (subgraph_graph_orientation f x) last).
Local Notation delta x := (exterior_power_map (hom_as_linear p) d (rho x)).
Local Notation w := (fun x : EZ => massZ (delta x)).
Local Notation mu := (measure_with_density Leb (real_total_integrand w)).
Local Notation nu := (measure_pushforward lift mu).
Local Notation rep :=
  (@is_integration_representable_current R h2 (n + 1) d setT hU Q).

(** Source for [subgraph_vertical_variation_le_graph_density]:
    the vertical variation estimate on p. 487 of Federer 4.5.9,
    with the projected contraction mass as density. The Radon law
    for this measure follows from the base boundary representation.
    The pointwise mass estimate bounds the positive compact gauges
    by the integral transported to the base, by 2.4.10 and 2.4.18. *)
Lemma subgraph_vertical_variation_le_graph_density :
  @is_radon_measure R EZ mu -> exists hQ : rep, forall B,
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) d setT hU Q hQ B <=
    measure_pushforward g mu B)%E.
Proof.
move=> hMuR.
have hm := euclidean_lebesgue_is_measure R n.
have hr := euclidean_radon_norm_presentation hm
  (@euclidean_lebesgue_radon R n).
have hField := @subgraph_vertical_projected_density R h2 d f hLip.
have hW := @current_density_mass_measurable R h2 n d EZ Leb hm
  (fun x => delta x)
  (integrable_dual_field_weak_measurable hField).
have hPos x : 0 <= w x := real_functional_norm_nonnegative
  (@current_mass_pairing_norm R h2 n d (delta x)).
have hWPos := map_slice_real_nonnegative_locus hm hPos.
have hMu := measure_with_density_is_measure hm hWPos.
have hNu := measure_pushforward_is_measure lift hMu.
have hNuR := @subgraph_graph_lift_radon R n f hLip mu hMu hMuR.
have [hLift _] := @subgraph_graph_lift_proper R n f hLip.
have hWeak : @is_current_weak_sequence_limit R h2 (n + 1) d setT hU
    (fun _ => Q) Q.
  by move=> psi e he; exists 0%N => i _; rewrite subrr normr0.
pose F := @radon_positive_compact_integral R UT nu hNu hNuR.
have hBounds h (hH : positive_function_lattice
    (@compactly_supported_continuous_functions R UT) h) :
    exists b : nat -> R,
      (forall eps : R, 0 < eps -> exists N : nat, forall i : nat,
        (N <= i)%N -> `|b i - F h| < eps) /\
      forall i (psi : D),
        (forall y : UT, AN (tv psi (set_val y)) <= h y) -> cv Q psi <= b i.
  exists (fun _ => F h).
  split; first by move=> e he; exists 0%N => i _; rewrite subrr normr0.
  move=> _ psi hPsi.
  have hI := @subgraph_graph_vertical_contraction_action R h2 d f hLip psi.
  have hH' := @radon_weighted_pushforward_compact_integral R EZ UT Leb mu
    hm hr hMu hMuR w lift
    (measure_with_density_laws Leb (real_total_integrand w)) hW hWPos
    hLift hNu hNuR h hH.
  rewrite -lee_fin.
  apply: (@measure_integral_monotone R EZ Leb hm _ _ _ _ hI hH').
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)) => x _.
  exists (pairing (rho x) (tv psi (g x)))%:E, (h (lift x) * w x)%:E.
  split; first exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin.
  apply: le_trans (ler_norm _) _.
  apply: le_trans (real_functional_norm_bound
    (@current_mass_pairing_norm R h2 (n + 1) d (rho x)) (tv psi (g x))) _.
  have hC : 0 <= AN (tv psi (g x)) := real_seminorm_nonnegative
    (@current_form_comass_real_norm R h2 (n + 1) d).1 _.
  have hM := @subgraph_vertical_mass_le_projection R h2 d f x.
  apply: le_trans (ler_wpM2r hC hM) _.
  have hg : AN (tv psi (g x)) <= h (lift x) := hPsi (lift x).
  have hk := ler_wpM2l (hPos x) hg.
  by rewrite [w x * h (lift x)]mulrC in hk.
have hQ := @current_weak_limit_compact_bounds_representable R h2
  (n + 1) d setT hU (fun _ => Q) Q hWeak nu hNu hNuR hBounds.
exists hQ => B.
rewrite current_open_ambient_variation_actual.
have h := @current_weak_limit_compact_bounds_variation R h2
  (n + 1) d setT hU (fun _ => Q) Q hWeak nu hNu hNuR hBounds hQ
  (set_val @^-1` B).
exact: h.
Qed.

Local Notation hV := (@normal_top_base_interior R n).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation bvar T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV (bd T) hT).

(** Source for [subgraph_graph_projected_vertical_variation]: the
    projected last-coordinate contraction in Federer 4.5.9, p. 487,
    is bounded by the variation of the base boundary. Pushing forward
    the graph bound uses p o g = 1. *)
Lemma subgraph_graph_projected_vertical_variation
    (T : @current_space R h2 n setT hV n)
    (hT : @is_integration_representable_current R h2 n d setT hV (bd T)) :
  @subgraph_current_restriction R h2 n T f -> exists hQ : rep, forall B,
    (measure_pushforward p
      (@CurrentOpenAmbientVariation.value R h2 (n + 1) d setT hU Q hQ) B
      <= bvar T hT B)%E.
Proof.
move=> hRes.
have eT := @subgraph_lipschitz_boundary_ambient_variation R h2 d f hLip
  T hT hRes.
have hR : @is_radon_measure R EZ mu.
  rewrite -eT current_open_ambient_variation_actual.
  clear eT hRes.
  move: (bd T) hT => P hP.
  pose hFull := fun (x : Z) (_ : True) => @norm_full_domain_interior R Z
    (inner_norm (@euclidean_inner_productP R n)) x.
  have eV : hV = hFull by exact: Prop_irrelevance.
  move: P hP; rewrite eV => P hP.
  exact: (current_ambient_variation_laws hP).2.
have [hQ hQle] := subgraph_vertical_variation_le_graph_density hR.
exists hQ => B.
rewrite eT.
have hLe := hQle (p @^-1` B).
have eProj : measure_pushforward p (measure_pushforward g mu) = mu.
  rewrite measure_pushforward_composition.
  have -> : (fun x : EZ => p (g x)) = id.
    apply: funext => x; exact: subgraph_graph_projection.
  by apply: funext => A.
by rewrite -eProj; exact: hLe.
Qed.

End SubgraphVerticalVariation.
