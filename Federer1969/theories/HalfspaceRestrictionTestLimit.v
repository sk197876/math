(** Federer (1969), 4.1.32, p. 393: the
    original closed-halfspace restriction is the limit
    on every actual test of the smooth closed-side
    multipliers. Apply the preceding bounded-convergence
    theorem with the absolute original test pairing
    as dominator. Neither finite total mass nor
    a null boundary is assumed.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import MeasureUP
  Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormRegularityOperations InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingForms
  AlternatingPairing CurrentDomain CurrentCoefficientNorms CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed MultivectorDualSealed
  DistributionVariationDomain DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP SmoothTestSpaces SmoothTestEvaluation
  SmoothTestScalarMultiplier HalfspaceCutoffSequenceUP HalfspaceCutoffSequenceSealed
  PolyhedralHalfspaceGeometry CurrentMeasurableRestriction
  PartialFunctionUP PairingLinear CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasureIntegralUP SummableRealArithmetic
  MeasureSubsetIntegral SummableRealFunctionUP
  RealSubsetCharacteristicIntegral RealEventuallyDominatedIntegralLimit
  ExtendedRealOrderLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HalfspaceRestrictionTestLimit.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Y:=(A_m X R^o m).
Local Notation NY:=(@current_form_comass R h2 n m).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n m).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).
Local Notation E:=(@current_smooth_space R h2 n U hU m).
Local Notation ev:=(@current_smooth_value R h2 n U hU m).
Local Notation hE:=(@current_smooth_space_laws R h2 n U hU m).
Local Notation DT:=(@current_test_space R h2 n U hU m).
Local Notation value:=(@current_test_value R h2 n U hU m).
Variable a:Hom X R^o.
Variable c:R.
Local Notation gamma:=(@HalfspaceCutoffSequence.value R n a c).
Local Notation hGamma:=(@HalfspaceCutoffSequence.laws R n a c).

(** Source for [halfspace_scalar_on_open]: restrict the
    preceding smooth halfspace scalar to the original
    open U, using 3.1.11's class rules on
    pp. 220–223, supporting 4.1.32, p. 393. *)
Local Definition halfspace_scalar_on_open k:
    norm_class_all_orders hNX (@scalar_absolute_value_norm R) U (gamma k).
Proof.
move=>j.
exact:(@norm_class_open_restriction R X R^o NX (fun t:R^o=>`|t|)
  hNX (@scalar_absolute_value_norm R) (fun _=>True) U (gamma k) j
  (fun x hx=>I) hU (halfspace_cutoff_sequence_smooth hGamma k j)).
Qed.

(** Source for [halfspace_multiplier_test]: the actual
    original compact test multiplied by the smooth
    closed-side scalar, supporting 4.1.32, p. 393.
    The operator uses the existing smooth multiplier
    and compact-support lift. *)
Definition halfspace_multiplier_test k:Hom DT DT:=
  @smooth_test_scalar_multiplier R X Y NX NY hNX hNY U E ev hE
    (gamma k) (halfspace_scalar_on_open k).

(** Source for [halfspace_multiplier_test_values]: the
    original halfspace test has exactly the pointwise
    value gamma_k(x) phi(x), supporting
    4.1.32, p. 393. *)
Lemma halfspace_multiplier_test_values k phi x:U x->
  value (halfspace_multiplier_test k phi) x=gamma k x*:value phi x.
Proof.
exact:(@smooth_test_scalar_multiplier_value R X Y NX NY hNX hNY U E ev hE
  (gamma k) (halfspace_scalar_on_open k) phi x).
Qed.

Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation eta:=(@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Local Notation hRep:=(@NormalisedCurrent.laws R h2 n m U hU T hT).
Local Notation hBase:=(normalised_distribution_representation_laws hRep).
Local Notation hm:=(distribution_representation_measure hBase).
Local Notation A:=[set x:UT|a (set_val x)<=c].
Hypothesis hA:measure_measurable mu A.
Local Notation Restriction:=(@current_measurable_restriction R h2 n m U hU T hT A hA).

(** Source for [halfspace_restriction_test_limit]: the
    literal original restriction is determined by the
    limits of the common closed-side smooth tests,
    supporting the finite linear extensions in
    Federer 4.1.32, p. 393. The statement
    retains every representation and measurability witness. *)
Theorem halfspace_restriction_test_limit (phi:DT):
  extended_order_limit
    (fun k=>(@current_value R h2 n U hU m T (halfspace_multiplier_test k phi))%:E)
    (@current_value R h2 n U hU m Restriction phi)%:E.
Proof.
pose F:=fun x:UT=>pairing (eta x) (value phi (set_val x)).
pose chi:=@CharacteristicFunction.value R UT A.
have hChi:=@CharacteristicFunction.laws R UT A.
pose f:=fun k (x:UT)=>gamma k (set_val x)*F x.
pose limit:=fun x:UT=>chi x*F x.
have hOriginal:is_measure_integral mu (real_total_integrand F)
    (@current_value R h2 n U hU m T phi)%:E.
  have h:=distribution_representation_action hBase phi.
  change (is_measure_integral mu (real_total_integrand
    (fun x:UT=>@MultivectorDual.evaluation R X m (eta x) (value phi (set_val x))))
    (@current_value R h2 n U hU m T phi)%:E) in h.
  have hPoint : (fun x:UT=>@MultivectorDual.evaluation R X m (eta x)
      (value phi (set_val x))) = F.
    apply: funext=>x; exact (@MultivectorDual.laws R X m (eta x)
      (value phi (set_val x))).
  by rewrite hPoint in h.
have hAbsolute:is_measure_summable mu (real_total_integrand (fun x=>`|F x|)).
  apply: (@summable_real_absolute R UT mu hm F).
  exists (@current_value R h2 n U hU m T phi); exact hOriginal.
have hIntegrals k:is_measure_integral mu (real_total_integrand (f k))
    (@current_value R h2 n U hU m T (halfspace_multiplier_test k phi))%:E.
  have h:=distribution_representation_action hBase (halfspace_multiplier_test k phi).
  have hPoint:(fun x:UT=>@MultivectorDual.evaluation R X m (eta x)
      (value (halfspace_multiplier_test k phi) (set_val x)))=f k.
    apply:funext=>x.
    rewrite MultivectorDual.laws
      (halfspace_multiplier_test_values k phi (set_valP x)).
    by rewrite /f /F -!pairing_rightE linearZ.
  by rewrite hPoint in h.
have hLimit:is_measure_integral mu (real_total_integrand limit)
    (@current_value R h2 n U hU m Restriction phi)%:E.
  apply:(@real_subset_characteristic_integral R UT mu A chi F
    (@current_value R h2 n U hU m Restriction phi)%:E hChi).1.
  exact:current_measurable_restriction_action.
apply:(@real_eventually_dominated_known_integral_limit R UT mu hm f limit
  (fun x=>`|F x|) _ _ hAbsolute hIntegrals hLimit).
- move=>k x;have hBounds:=halfspace_cutoff_sequence_bounds hGamma k (set_val x).
  rewrite /f normrM (ger0_norm (andP hBounds).1).
  have hNonnegative:0<=`|F x| := normr_ge0 _.
  nra.
- move=>x;case:(pselect (A x))=>hx.
  + exists 0%N=>k hk;rewrite /f /limit /chi.
    rewrite (@halfspace_cutoff_sequence_closed_side R n a c gamma hGamma k (set_val x) hx)
      (characteristic_on_set hChi hx);by rewrite !mul1r.
  + have hOutside:c<a (set_val x).
      rewrite ltNge;apply/negP;exact:hx.
    have[N hN]:=@halfspace_cutoff_sequence_outside R n a c gamma hGamma (set_val x) hOutside.
    exists N=>k hk;rewrite /f /limit /chi (@hN k hk) (characteristic_off_set hChi hx).
    by rewrite !mul0r.
Qed.
End HalfspaceRestrictionTestLimit.
