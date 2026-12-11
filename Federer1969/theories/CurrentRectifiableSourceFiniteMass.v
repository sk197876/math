(** Federer (1969), 4.1.30, p. 387:
    summability gives finite mass of the actual
    source current. Reuse the earlier non-Radon
    partial-density mass bound from 4.1.28,
    p. 385; no integer length is used. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing
  CurrentCoefficientNorms CurrentSpaces CurrentMassSealed SmoothCompactSet
  PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition
  PartialFunctionSourcePostcomposition PartialNormPower RealPower
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralGraphEquivalence ExtendedRealOrderTopology SummableRealFunctionUP HausdorffMeasure
  CurrentPartialDensityMassBound CurrentRectifiableFieldUP CurrentRectifiableSourceUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_source_finite_mass]: M(H^m wedge
    xi) is finite for the original field
    in 4.1.30, p. 387. It is
    a conclusion from the exact integral action,
    not an additional source hypothesis. *)
Theorem current_rectifiable_source_finite_mass (R:realType) (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (T:@current_space R h2 n U hU m):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_current_rectifiable_source R h2 n m U hU xi T->
  (@CurrentMass.value R h2 n m U hU T < +oo)%E.
Proof.
move=>hXi hT.
pose X:=R_n R n;pose V:=exterior_power X m.
pose VN:=@current_vector_mass R h2 n m.
pose hVN:=@current_vector_mass_real_norm R h2 n m.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose f:=partial_function_total (fun x=>(xi x:real_norm_metric_space hVN)).
have[b hIntegral]:=current_rectifiable_field_summable hXi.
have hDomain:measure_almost_everywhere H (partial_function_domain f).
  rewrite /f partial_function_total_domain;exact:measure_almost_everywhere_true hH.
have hNorm:is_measure_integral H (partial_norm_power VN 1%R f) b%:E.
  apply:(measure_integral_graph_equivalent _ hIntegral)=>x y.
  rewrite real_total_integrand_graph /partial_norm_power /partial_function_postcompose.
  split.
  - move=>hValue;exists (xi x);split;first reflexivity.
    by rewrite real_power_one_exponent //;exact:real_seminorm_nonnegative hVN.1 _.
  - move=>[v [hV hValue]].
    change (xi x=v) in hV.
    rewrite -hV real_power_one_exponent in hValue;
      last exact:real_seminorm_nonnegative hVN.1 _.
    exact:hValue.
have hAction:forall phi:@current_test_space R h2 n U hU m,
    is_measure_integral H (partial_function_source_postcompose f
      (fun x v=>((pairing v (@current_test_value R h2 n U hU m phi x))%:E:
        extended_real_line R))) (@current_value R h2 n U hU m T phi)%:E.
  move=>phi;apply:(measure_integral_graph_equivalent _ (hT phi))=>x y.
  rewrite real_total_integrand_graph /partial_function_source_postcompose.
  split.
  - move=>hValue;exists (xi x);by split.
  - move=>[v [hV hValue]].
    change (xi x=v) in hV;by rewrite hV.
have hBound:=@current_partial_density_mass_bound R h2 n m U hU H hH f T b%:E
  hDomain hNorm hAction.
exact:le_lt_trans hBound (ltry b).
Qed.
