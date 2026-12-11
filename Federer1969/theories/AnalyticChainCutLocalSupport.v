(** Federer (1969), 4.2.28, p. 434. Measurable cuts used to
    paste the local block sums retain the original local
    action on the cut interior and preserve every open
    annihilation of the cut carrier. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms AlternatingPairing PairingLinear CurrentDomain CurrentSpaces
  CurrentSupportAgreement CurrentSupportGeometry CurrentMeasurableRestriction
  CurrentRadonSupport CurrentIntegrationCriterion CurrentSlicesUP
  SmoothFunctionSupport NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  MeasureSubsetIntegral MeasureIntegralUniqueness SubsetIntegralAlmostZero
  SummableRealFunctionUP PartialFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticCutLocalSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation CT := (@current_space R h2 n W hW m).
Local Notation UT := (current_domain R n W).
Local Notation spt := (@current_support R h2 n W hW m).
Local Notation action := (@current_value R h2 n W hW m).
Local Notation eval := (@current_test_value R h2 n W hW m).
Local Notation testSpt := (@current_test_support R h2 n m W hW).
Variables (T : CT)
  (hT : @is_integration_representable_current R h2 n m W hW T).
Local Notation mu := (@NormalisedCurrent.measure R h2 n m W hW T hT).
Local Notation eta := (@NormalisedCurrent.auxiliary_density R h2 n m W hW T hT).
Local Notation hm := (distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m W hW T hT))).
Local Notation cut A hA :=
  (@current_measurable_restriction R h2 n m W hW T hT A hA).

(** Source for [analytic_chain_cut_local_support]:
    the cut used in the compact generation of Federer 4.2.28,
    p. 434 annihilates tests in an open set where the retained
    carrier misses the original support. *)
Theorem analytic_chain_cut_local_support (A : set UT)
    (hA : measure_measurable mu A) (O : set X) :
  @open XT O ->
  (forall x : UT, A x -> O (set_val x) -> ~ spt T (set_val x)) ->
  spt (cut A hA) `<=` W `\` O.
Proof.
move=> hO hDisjoint.
have hZero psi : testSpt psi `<=` O -> action (cut A hA) psi = 0.
  move=> hPsi.
  pose F x := pairing (eta x) (eval psi (set_val x)).
  have hZeroIntegral : is_measure_subset_integral mu A
      (real_total_integrand F) 0%E.
    apply: (@subset_integral_almost_zero R UT mu hm A).
    apply: (@measure_almost_everywhere_on_implication R UT mu A _).2.
    have hCarried := @current_radon_outside_support_null R h2 n m W hW T hT.
    apply: (@measure_almost_everywhere_mono R UT mu hm
      [set x : UT | spt T (set_val x)]).
    - move=> x hx hxA.
      apply/real_total_integrand_graph.
      have hTest : eval psi (set_val x) = 0.
        apply: contrapT=> hNonzero.
        have hSupp := @smooth_function_nonzero_in_support R X (A_m X R^o m)
          NX hNX W (@current_test_space R h2 n W hW m) eval psi
          (set_val x) (set_valP x) hNonzero.
        exact: (hDisjoint x hxA (@hPsi _ hSupp)) hx.
      by rewrite /F hTest -pairing_rightE linear0.
    have e : (~` [set x : UT | spt T (set_val x)]) =
        [set x : UT | ~ spt T (set_val x)] by [].
    by rewrite /measure_almost_everywhere e.
  have hValue := @current_measurable_restriction_action R h2 n m W hW
    T hT A hA psi.
  exact: EFin_inj (measure_integral_unique hValue hZeroIntegral).
have h := @current_support_difference_agreement R h2 n m W hW
  (cut A hA) 0 O hO.
have hEq psi : testSpt psi `<=` O ->
    action (cut A hA) psi = action 0 psi.
  by move=> hp; rewrite hZero // linear0 hom_zeroE.
by move: (h hEq); rewrite subr0.
Qed.

(** Source for [analytic_chain_cut_interior_agreement]:
    the original cut and uncut currents agree on every open
    set inside the cut, in the local pasting of Federer
    4.2.28, p. 434. *)
Theorem analytic_chain_cut_interior_agreement (A : set UT)
    (hA : measure_measurable mu A) (O : set X) :
  @open XT O -> (forall x : UT, O (set_val x) -> A x) ->
  spt (T - cut A hA) `<=` W `\` O.
Proof.
move=> hO hSub.
have hB := @measure_measurable_complement R UT mu A hA.
have hAB x : A x <-> ~ (~` A) x.
  split; first by move=> hx hn; exact: hn hx.
  by move=> hn; apply: contrapT; exact hn.
have e := @current_measurable_restriction_complement_pair
  R h2 n m W hW T hT A (~` A) hA hB hAB.
have eDiff : T - cut A hA = cut (~` A) hB.
  by rewrite {1}e addrC addKr.
rewrite eDiff.
apply: (@analytic_chain_cut_local_support (~` A) hB O hO).
by move=> x hx hxO; exfalso; exact: hx (hSub x hxO).
Qed.
End AnalyticCutLocalSupport.
