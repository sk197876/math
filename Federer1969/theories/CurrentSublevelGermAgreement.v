(** Federer (1969), 4.3.18, p. 459. Restriction to a closed
    scalar sublevel preserves equality of represented currents
    on an open neighbourhood. Localise the dominated convergence
    argument of 4.2.1, pp. 395–396, to a relatively compact open set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  RealMetricBackground SmoothCompactSet IsotropyGroupTopology CurrentSpaces CurrentDomain CurrentEvaluation
  CurrentCoefficientNorms AlternatingForms
  CurrentSupportGeometry CurrentSupportAgreement CurrentIntegrationCriterion CurrentMassSealed
  CurrentMeasurableRestriction CurrentMeasurableRestrictionIntersection CurrentMeasurableRestrictionWhole
  CurrentSlicesUP CurrentSliceFlatLength CompactRepresentedCurrentMass AnalyticChainCutLocalSupport
  CurrentSublevelLocalTestApproximation NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP MeasureUP MeasureBasic MeasureFiniteClosure
  BorelRegularMeasureUP RadonBorelRegularity TopologicalBorel BorelFunctionBasic
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentSublevelGermAgreement.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation D := (@current_test_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation support := (@current_test_support R h2 n m Full hFull).
Local Notation value := (@current_test_value R h2 n Full hFull m).
Local Notation act := (@current_value R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m Full hFull).
Local Notation Mu T hT := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation Cut T hT A hA := (@current_measurable_restriction R h2 n m Full hFull T hT A hA).
Variable u : X -> R.
Hypothesis hu : continuous (u : XT -> real_line_metric R).
Variable r : R.
Local Notation A := (@current_slice_closed_sublevel R n Full u r).
Local Notation MA T hT := (@current_slice_closed_sublevel_measurable R h2 n Full hFull u hu m T hT r).
Local Notation Sub T hT := (Cut T hT A (MA T hT)).
Variable O : set XT.
Hypothesis hO : open O.
Hypothesis hC : compact (closure O).
Local Notation B := (@set_val X Full @^-1` O).

Local Lemma sublevel_germ_current_test (T S : C) phi :
  spt (T-S) `<=` ~` O -> support phi `<=` O -> act T phi = act S phi.
Proof.
move=> hOff hPhi; apply/eqP; rewrite -subr_eq0.
have h := @current_test_disjoint_support_zero R h2 n m Full hFull (T-S) phi
  (fun x hx hp => hOff x hx (hPhi x hp)).
rewrite linearB in h.
by apply/eqP; exact h.
Qed.

Local Lemma sublevel_germ_open_measurable (T : C) (hT : Rep T) : measure_measurable (Mu T hT) B.
Proof.
have hBase := normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n m Full hFull T hT).
have hm := distribution_representation_measure hBase.
apply: (@borel_regular_borel_measurable R UT (Mu T hT) hm
  (radon_borel_regular hm (distribution_representation_radon hBase))).
exact: (borel_function_preimage (continuous_borel_function (@set_type_val_continuous XT Full)) (open_borel_set hO)).
Qed.

Local Lemma sublevel_germ_cut_agreement (T : C) (hT : Rep T) phi :
  support phi `<=` O -> act T phi = act (Cut T hT B (sublevel_germ_open_measurable hT)) phi.
Proof.
move=> hPhi; apply: sublevel_germ_current_test hPhi.
have h := @analytic_chain_cut_interior_agreement R h2 n m Full hFull T hT B
  (sublevel_germ_open_measurable hT) O hO (fun x hx => hx).
by move=> x hx; exact: (h x hx).2.
Qed.

Local Lemma sublevel_germ_test_limit (T : C) (hT : Rep T) (phi : D) (psi : nat -> D) :
  support phi `<=` O -> (forall k, support (psi k) `<=` O) ->
  (forall k x, @current_form_comass R h2 n m
    (value (psi k) x-current_sublevel_ramp k r (u x)*:value phi x)<(k.+1%:R)^-1) ->
  extended_order_limit (fun k => (act T (psi k))%:E) (act (Sub T hT) phi)%:E.
Proof.
move=> hPhi hPsi hUniform.
pose hBT := sublevel_germ_open_measurable hT.
pose S := Cut T hT B hBT.
pose hS := @current_measurable_restriction_representable R h2 n m Full hFull T hT B hBT.
have hSK := @analytic_chain_cut_local_support R h2 n m Full hFull T hT B hBT _
  (closed_openC (@closed_closure XT O))
  (fun x hx hNot _ => hNot (@subset_closure XT O (set_val x) hx)).
pose K := @Build_smooth_compact_set R X N hN Full (closure O) (subsetT _) hC.
have hSC : @compact XT (spt S).
  apply: (@current_support_compact_bound R h2 n m Full hFull K S)=> x hx.
  by apply: contrapT=> hNot; exact: (hSK x hx).2 hNot.
have hMass := @compact_represented_current_finite_mass R h2 n m Full hFull S hS hSC.
have hLimit := @current_sublevel_restriction_limit R h2 n m Full hFull u hu S hS hMass r phi psi hUniform.
pose P := Sub T hT.
pose hP := @current_measurable_restriction_representable R h2 n m Full hFull T hT A (MA T hT).
pose hBP := sublevel_germ_open_measurable hP.
have hm := distribution_representation_measure (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).
have hBA := @measure_measurable_intersection R UT (Mu T hT) hm B A hBT (MA T hT).
have hAB := @measure_measurable_intersection R UT (Mu T hT) hm A B (MA T hT) hBT.
have e1 := @current_measurable_restriction_intersection R h2 n m Full hFull T hT B hBT hS
  A (MA T hT) (MA S hS) hBA.
have e2 := @current_measurable_restriction_intersection R h2 n m Full hFull T hT A (MA T hT) hP
  B hBT hBP hAB.
have eCut : Sub S hS = Cut P hP B hBP.
  rewrite e1 e2.
  exact: (@current_measurable_restriction_set_congruence R h2 n m Full hFull T hT
    (B `&` A) (A `&` B) hBA hAB (setIC B A)).
have eSeq : (fun k => (act T (psi k))%:E) = (fun k => (act S (psi k))%:E).
  by apply: funext=> k; rewrite (sublevel_germ_cut_agreement hT (hPsi k)).
by rewrite eSeq (sublevel_germ_cut_agreement hP hPhi) -eCut.
Qed.

(** Source for [current_sublevel_germ_agreement]: the boundary
    trace comparison in Federer 4.3.18, p. 459. The two represented
    currents act equally on the same local approximating tests. *)
Theorem current_sublevel_germ_agreement (T S : C) (hT : Rep T) (hS : Rep S) :
  spt (T-S) `<=` ~` O -> spt (Sub T hT-Sub S hS) `<=` ~` O.
Proof.
move=> hOff.
have hEqual phi : support phi `<=` O -> act (Sub T hT) phi = act (Sub S hS) phi.
  move=> hPhi.
  have [psi [hPsi hUniform]] := @current_sublevel_local_test_approximation R h2 n m u hu O r phi hO hPhi.
  have hL := @sublevel_germ_test_limit T hT phi psi hPhi hPsi hUniform.
  have hR := @sublevel_germ_test_limit S hS phi psi hPhi hPsi hUniform.
  have eSeq : (fun k => (act T (psi k))%:E) = (fun k => (act S (psi k))%:E).
    by apply: funext=> k; rewrite (sublevel_germ_current_test hOff (hPsi k)).
  rewrite eSeq in hL.
  exact: EFin_inj (extended_order_limit_unique hL hR).
have h := @current_support_difference_agreement R h2 n m Full hFull (Sub T hT) (Sub S hS) O hO hEqual.
by move=> x hx; exact: (h x hx).2.
Qed.
End CurrentSublevelGermAgreement.
