(** Federer (1969), 4.1.32, p. 393: a halfspace cut
    of E^m restricted to B is exactly E^m restricted to the
    intersection. Compare both literal coordinate integrals using
    the common smooth closed-side tests, rather than identifying
    arbitrary normalization choices. No null-boundary, finite-mass
    or nonempty-region premise is added.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers
  AlternatingForms AlternatingPairing PairingLinear CurrentSpaces CurrentEvaluation
  CurrentIntegrationCriterion EuclideanLebesgueDimensions
  EuclideanCharacteristicRestriction EuclideanDistributionMeasureContext
  PolyhedralHalfspaceGeometry HalfspaceCurrentRestriction
  HalfspaceRestrictionTestLimit HalfspaceCutoffSequenceUP HalfspaceCutoffSequenceSealed
  CharacteristicFunctionUP CharacteristicFunctionSealed
  RestrictedSubsetIntersectionIntegral RestrictedIntegralIdentity
  RealSubsetCharacteristicIntegral RealEventuallyDominatedIntegralLimit
  TopologicalBorel PartialFunctionUP MeasureUP MeasureRestriction MeasureFiniteClosure
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureSubsetIntegral SummableRealFunctionUP SummableRealArithmetic
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EuclideanHalfspaceRestriction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable m:nat.
Local Notation X:=(R_n R m).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R m)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation Leb:=(@euclidean_lebesgue_measure R m).
Local Notation hLeb:=(@euclidean_lebesgue_is_measure R m).
Variable B:set X.
Hypothesis hB:measure_measurable Leb B.
Variable a:Hom X R^o.
Variable c:R.
Local Notation A:=(@polyhedral_closed_halfspace R m a c).

(** Source for [euclidean_halfspace_measurable]: the original
    affine closed halfspace is Lebesgue measurable, supporting the
    finite-cut proof in Federer 4.1.32, p. 393. *)
Lemma euclidean_halfspace_measurable:measure_measurable Leb A.
Proof.
apply:euclidean_distribution_measure_borel;apply:closed_borel_set.
exact:polyhedral_halfspace_closed.
Qed.

Local Notation hA:=euclidean_halfspace_measurable.
Local Notation hBA:=(measure_measurable_intersection hLeb hB hA).
Local Notation T:=(@euclidean_fundamental_restricted_current R h2 m B hB).
Variable hT:@is_integration_representable_current R h2 m m Full hFull T.
Local Notation Target:=(@euclidean_fundamental_restricted_current R h2 m (B `&` A) hBA).

(** Source for [euclidean_halfspace_restriction]:
    (E^m restricted B) restricted {a<=c}=E^m restricted (B intersect
    {a<=c}), retaining the actual currents and every original
    representation witness in the finite-cut argument of Federer
    4.1.32, p. 393. The result includes m=0 and empty intersections. *)
Theorem euclidean_halfspace_restriction:
  @halfspace_current_restriction R h2 m m Full hFull a c T hT=Target.
Proof.
apply:(@current_values_extensional R h2 m m Full hFull)=>phi.
pose mu:=measure_restrict Leb B.
pose hm:=measure_restrict_is_measure hLeb B.
pose F x:=pairing (e_lambda (@coordinate_basis R m) (ord_tuple m))
  (@current_test_value R h2 m Full hFull m phi x).
pose gamma:=@HalfspaceCutoffSequence.value R m a c.
pose hGamma:=@HalfspaceCutoffSequence.laws R m a c.
pose chi:=@CharacteristicFunction.value R X A.
pose hChi:=@CharacteristicFunction.laws R X A.
pose Test:=@halfspace_multiplier_test R h2 m m Full hFull a c.
pose values k:=@current_value R h2 m Full hFull m T (Test k phi).
pose target:=@current_value R h2 m Full hFull m Target phi.
have hOriginal:is_measure_integral mu (real_total_integrand F)
    (@current_value R h2 m Full hFull m T phi)%:E.
  apply:(@restricted_integral_zero_extension_iff R X Leb hLeb B
    (real_total_integrand F) _ hB).2.
  exact:euclidean_fundamental_restricted_action.
have hAbsolute:is_measure_summable mu (real_total_integrand (fun x=>`|F x|)).
  apply:(@summable_real_absolute R X mu hm F).
  exists (@current_value R h2 m Full hFull m T phi);exact:hOriginal.
have hIntegrals k:is_measure_integral mu
    (real_total_integrand (fun x=>gamma k x*F x)) (values k)%:E.
  have h:=(@restricted_integral_zero_extension_iff R X Leb hLeb B
    (real_total_integrand (fun x=>pairing
      (e_lambda (@coordinate_basis R m) (ord_tuple m))
      (@current_test_value R h2 m Full hFull m (Test k phi) x)))
    (values k)%:E hB).2
      (@euclidean_fundamental_restricted_action R h2 m B hB (Test k phi)).
  have hPoint:(fun x=>pairing (e_lambda (@coordinate_basis R m) (ord_tuple m))
      (@current_test_value R h2 m Full hFull m (Test k phi) x))=
      (fun x=>gamma k x*F x).
    apply:funext=>x.
    rewrite (@halfspace_multiplier_test_values R h2 m m Full hFull a c k phi x I).
    by rewrite /F -!pairing_rightE linearZ.
  by rewrite hPoint in h.
have hTarget:is_measure_integral mu (real_total_integrand (fun x=>chi x*F x))
    target%:E.
  apply:(@real_subset_characteristic_integral R X mu A chi F target%:E hChi).1.
  apply:(@restricted_subset_intersection_integral_iff R X Leb hLeb B A
    hB hA (real_total_integrand F) target%:E).2.
  exact:euclidean_fundamental_restricted_action.
have hLimit:extended_order_limit (fun k=>(values k)%:E) target%:E.
  apply:(@real_eventually_dominated_known_integral_limit R X mu hm
    (fun k x=>gamma k x*F x) (fun x=>chi x*F x) (fun x=>`|F x|)
    values target hAbsolute hIntegrals hTarget).
  - move=>k x;have hBounds:=halfspace_cutoff_sequence_bounds hGamma k x.
    rewrite normrM (ger0_norm (andP hBounds).1).
    have hNonnegative:0<=`|F x| := normr_ge0 _;nra.
  - move=>x;case:(pselect (A x))=>hx.
    + exists 0%N=>k hk; rewrite /chi.
      rewrite (@halfspace_cutoff_sequence_closed_side R m a c gamma hGamma k x hx)
        (characteristic_on_set hChi hx);by rewrite !mul1r.
    + have hOutside:c<a x.
        rewrite ltNge;apply/negP;exact:hx.
      have[N hN]:=@halfspace_cutoff_sequence_outside R m a c gamma hGamma x hOutside.
      exists N=>k hk; rewrite /chi.
      by rewrite (@hN k hk) (characteristic_off_set hChi hx) !mul0r.
have hRestriction:=@halfspace_restriction_test_limit R h2 m m Full hFull
  a c T hT (@halfspace_current_restriction_measurable R h2 m m
    Full hFull a c T hT) phi.
exact:EFin_inj (extended_order_limit_unique hRestriction hLimit).
Qed.
End EuclideanHalfspaceRestriction.
