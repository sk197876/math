(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.28(4), p. 385,
    and 4.1.30, p. 388: the mass
    of a current with a literal total density
    is bounded by the original norm integral.
    This is only a total-field adapter for
    the preceding partial-density theorem. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology
  Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingPairing CurrentCoefficientNorms CurrentSpaces
  CurrentMassSealed PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition
  PartialFunctionSourcePostcomposition PartialNormPower RealPower
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP CurrentPartialDensityMassBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_total_density_mass_bound]: the original
    partial-density mass bound in 4.1.28(4), p. 385,
    applied to the exact total residual density
    used in 4.1.30, p. 388. The
    measure may fail local finiteness on the
    ambient space, and the current need not be normal. *)
Theorem current_total_density_mass_bound (R:realType) (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (gamma:set (R_n R n)->\bar R) (hGamma:is_measure gamma)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (T:@current_space R h2 n U hU m) (b : \bar R):
  is_measure_integral gamma
    (real_total_integrand (fun x=>@current_vector_mass R h2 n m (xi x))) b->
  (forall phi:@current_test_space R h2 n U hU m,
    is_measure_integral gamma (real_total_integrand
      (fun x=>pairing (xi x) (@current_test_value R h2 n U hU m phi x)))
      (@current_value R h2 n U hU m T phi)%:E)->
  (@CurrentMass.value R h2 n m U hU T<=b)%E.
Proof.
move=>hIntegral hT.
pose X:=R_n R n.
pose VN:=@current_vector_mass R h2 n m.
pose hVN:=@current_vector_mass_real_norm R h2 n m.
pose f:=partial_function_total (fun x=>(xi x:real_norm_metric_space hVN)).
have hDomain:measure_almost_everywhere gamma (partial_function_domain f).
  rewrite /f partial_function_total_domain;exact:measure_almost_everywhere_true hGamma.
have hNorm:is_measure_integral gamma (partial_norm_power VN 1%R f) b.
  apply:(measure_integral_graph_equivalent _ hIntegral)=>x y.
  rewrite real_total_integrand_graph /partial_norm_power /partial_function_postcompose.
  split.
  - move=>hValue;exists (xi x);split;first reflexivity.
    by rewrite real_power_one_exponent //;exact:real_seminorm_nonnegative hVN.1 _.
  - move=>[v [hV hValue]];change (xi x=v) in hV.
    rewrite -hV real_power_one_exponent in hValue;
      last exact:real_seminorm_nonnegative hVN.1 _.
    exact:hValue.
have hAction:forall phi:@current_test_space R h2 n U hU m,
    is_measure_integral gamma (partial_function_source_postcompose f
      (fun x v=>((pairing v (@current_test_value R h2 n U hU m phi x))%:E:
        extended_real_line R))) (@current_value R h2 n U hU m T phi)%:E.
  move=>phi;apply:(measure_integral_graph_equivalent _ (hT phi))=>x y.
  rewrite real_total_integrand_graph /partial_function_source_postcompose.
  split.
  - move=>hValue;exists (xi x);by split.
  - move=>[v [hV hValue]]; change (xi x=v) in hV.
    subst v; exact: hValue.
exact:(@current_partial_density_mass_bound R h2 n m U hU gamma hGamma f T b
  hDomain hNorm hAction).
Qed.
