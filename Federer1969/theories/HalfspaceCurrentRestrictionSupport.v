(** Federer (1969), 4.1.32, p. 393: the
    halfspace restriction retains exactly the compact
    support index K intersect A. Use the original
    variation's null complement of the actual support
    and the compact-test support criterion. Boundary
    points are retained; no null-boundary or finite
    total mass premise is added.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import MultivectorDualSealed LatticeL1ApproximationLaws
  Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing PairingLinear CurrentDomain CurrentSpaces
  CurrentEvaluation CurrentSupportGeometry CurrentSupportExtensionality
  SmoothFunctionSupport CurrentIntegrationCriterion CurrentRadonSupport NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  HalfspaceCurrentRestriction PolyhedralHalfspaceGeometry SmoothCompactSet
  CurrentMeasurableRestriction CharacteristicFunctionUP CharacteristicFunctionSealed
  RealSubsetCharacteristicIntegral MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HalfspaceCurrentRestrictionSupport.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).
Variable a:Hom X R^o.
Variable c:R.
Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation eta:=(@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Local Notation hRep:=(@NormalisedCurrent.laws R h2 n m U hU T hT).
Local Notation hBase:=(normalised_distribution_representation_laws hRep).
Local Notation hm:=(distribution_representation_measure hBase).
Local Notation A:=[set x:UT|a (set_val x)<=c].
Local Notation hA:=(@halfspace_current_restriction_measurable R h2 n m U hU a c T hT).
Local Notation S:=(@halfspace_current_restriction R h2 n m U hU a c T hT).
Local Notation chi:=(@CharacteristicFunction.value R UT A).
Local Notation hChi:=(@CharacteristicFunction.laws R UT A).
Local Notation support:=(@current_support R h2 n U hU m T).

(** Source for [halfspace_restriction_characteristic_action]:
    the original characteristic-multiplied test integral
    of 4.1.7, p. 356, for the closed
    halfspace used in 4.1.32, p. 393. *)
Local Lemma halfspace_restriction_characteristic_action phi:
  is_measure_integral mu (real_total_integrand
    (fun x:UT=>chi x*pairing (eta x)
      (@current_test_value R h2 n U hU m phi (set_val x))))
    (@current_value R h2 n U hU m S phi)%:E.
Proof.
apply:(@real_subset_characteristic_integral R UT mu A chi
  (fun x:UT=>pairing (eta x) (@current_test_value R h2 n U hU m phi (set_val x)))
  (@current_value R h2 n U hU m S phi)%:E hChi).1.
exact:current_measurable_restriction_action.
Qed.

(** Source for [halfspace_restriction_support_index]:
    if the original current is supported in K,
    its literal halfspace restriction is supported in
    precisely the required K intersect A, used
    in 4.1.32, p. 393. No larger
    neighbourhood or convex index is substituted. *)
Theorem halfspace_restriction_support_index (K:smooth_compact_set hNX U):
  support `<=` smooth_compact_carrier K->
  @current_support R h2 n U hU m S `<=`
    smooth_compact_carrier (@polyhedral_halfspace_compact_index R n U K a c).
Proof.
move=>hSupport.
pose L:=@polyhedral_halfspace_compact_index R n U K a c.
apply:(@current_support_compact_criterion R h2 n m U hU L S).2=>phi hPhi.
have hIntegral:=halfspace_restriction_characteristic_action phi.
have hAlmost:=@current_radon_outside_support_null R h2 n m U hU T hT.
have hEqual:measure_almost_equal mu
    (real_total_integrand (fun x:UT=>chi x*pairing (eta x)
      (@current_test_value R h2 n U hU m phi (set_val x))))
    (real_total_integrand (fun _=>0)).
  apply:(@measure_almost_everywhere_mono R UT mu hm _ _ _ hAlmost)=>x hx.
  have hValue:chi x*pairing (eta x)
      (@current_test_value R h2 n U hU m phi (set_val x))=0.
    case:(pselect (A x))=>hInside.
    + have hZero:@current_test_value R h2 n U hU m phi (set_val x)=0.
        apply:contrapT=>hNonzero.
        have hTestSupport:=@smooth_function_nonzero_in_support R X
          (A_m X R^o m) NX hNX U (@current_test_space R h2 n U hU m)
          (@current_test_value R h2 n U hU m) phi (set_val x) (set_valP x) hNonzero.
        have hOutside:~smooth_compact_carrier L (set_val x):=(hPhi _ hTestSupport).2.
        apply:hOutside;split;first exact:hSupport _ hx.
        exact:hInside.
      by rewrite hZero -pairing_rightE linear0 mulr0.
    + by rewrite (characteristic_off_set hChi hInside) mul0r.
  exists (0:R)%:E;split;rewrite real_total_integrand_graph=>//.
  by rewrite hValue.
exact:EFin_inj (measure_integral_unique (measure_integral_almost_equal hm hIntegral hEqual)
  (@real_total_zero_integral R UT mu hm)).
Qed.

(** Source for [halfspace_restriction_outside_support_zero]:
    a represented current supported strictly outside the
    original closed side has zero restriction, the
    one-sided case of the cut argument in
    4.1.32, p. 393. Support need not be compact. *)
Theorem halfspace_restriction_outside_support_zero:
  (forall x,support x->~polyhedral_closed_halfspace a c x)->S=0.
Proof.
move=>hOutside;apply:(@current_values_extensional R h2 n m U hU)=>phi.
rewrite linear0 hom_zeroE.
have hIntegral:=halfspace_restriction_characteristic_action phi.
have hAlmost:=@current_radon_outside_support_null R h2 n m U hU T hT.
have hEqual:measure_almost_equal mu
    (real_total_integrand (fun x:UT=>chi x*pairing (eta x)
      (@current_test_value R h2 n U hU m phi (set_val x))))
    (real_total_integrand (fun _=>0)).
  apply:(@measure_almost_everywhere_mono R UT mu hm _ _ _ hAlmost)=>x hx.
  exists (0:R)%:E;split;rewrite real_total_integrand_graph=>//.
  by rewrite (characteristic_off_set hChi (hOutside _ hx)) mul0r.
exact:EFin_inj (measure_integral_unique (measure_integral_almost_equal hm hIntegral hEqual)
  (@real_total_zero_integral R UT mu hm)).
Qed.

(** Source for [halfspace_restriction_full_support]: if
    the original support lies in A, the literal
    halfspace restriction is the original current,
    the other one-sided case of 4.1.32,
    p. 393. The boundary value is included. *)
Theorem halfspace_restriction_full_support:
  support `<=` polyhedral_closed_halfspace a c->S=T.
Proof.
move=>hInside;apply:(@current_values_extensional R h2 n m U hU)=>phi.
have hIntegral:=halfspace_restriction_characteristic_action phi.
have hOriginal:=distribution_representation_action hBase phi.
change (is_measure_integral mu (real_total_integrand
  (fun x:UT=>@MultivectorDual.evaluation R X m (eta x)
    (@current_test_value R h2 n U hU m phi (set_val x))))
  (@current_value R h2 n U hU m T phi)%:E) in hOriginal.
have hEvaluated : (fun x:UT=>@MultivectorDual.evaluation R X m (eta x)
    (@current_test_value R h2 n U hU m phi (set_val x))) =
    (fun x:UT=>pairing (eta x) (@current_test_value R h2 n U hU m phi (set_val x))).
  apply: funext=>x; exact (@MultivectorDual.laws R X m (eta x)
    (@current_test_value R h2 n U hU m phi (set_val x))).
rewrite hEvaluated in hOriginal.
have hAlmost:=@current_radon_outside_support_null R h2 n m U hU T hT.
have hEqual:measure_almost_equal mu
    (real_total_integrand (fun x:UT=>chi x*pairing (eta x)
      (@current_test_value R h2 n U hU m phi (set_val x))))
    (real_total_integrand (fun x:UT=>pairing (eta x)
      (@current_test_value R h2 n U hU m phi (set_val x)))).
  apply:(@measure_almost_everywhere_mono R UT mu hm _ _ _ hAlmost)=>x hx.
  exists (pairing (eta x) (@current_test_value R h2 n U hU m phi (set_val x)))%:E.
  split;rewrite real_total_integrand_graph=>//.
  by rewrite (characteristic_on_set hChi (hInside _ hx)) mul1r.
exact:EFin_inj (measure_integral_unique
  (measure_integral_almost_equal hm hIntegral hEqual) hOriginal).
Qed.
End HalfspaceCurrentRestrictionSupport.
