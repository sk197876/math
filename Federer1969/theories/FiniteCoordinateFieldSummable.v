(** Federer (1969), 2.3.2, p. 73,
    and 2.4.4, pp. 82–83,
    used for the finite-dimensional density in
    4.1.30, p. 388: summable basis
    coordinates give a summable vector field.
    Reuse the earlier finite-coordinate measurability
    and the original finite-sum integral laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Annihilator
  Hom RealNormUP NormMetric LinearBasis
  FiniteDualDimension FiniteNormMetricPolish FiniteCoordinateMeasurability
  RealMetricBackground PartialFunctionUP PartialFunctionBasic
  PartialAbsolutePartsGraph PartialExtendedOrderLoci MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureLpMembershipUP
  MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  SummableRealNormed TotalScalarMeasurability FiniteSignedRealIntegral
  TotalVectorNormIntegrability MeasureAbsoluteSummability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [finite_coordinate_field_lone]: finite coordinate
    assembly in the summability assertion of
    4.1.30, p. 388. Its proof
    uses the original basis expansion and
    finite scalar L1 arithmetic. No finite
    total measure or Radon premise is required. *)
Theorem finite_coordinate_field_lone (R:realType) (X:choiceType)
    (V:lmodType R) (N:V->R) (hN:is_real_norm N)
    d (b:'I_d->V) (hB:is_basis b)
    (mu:set X->\bar R) (hMu:is_measure mu) (w:X->V):
  (forall i,summable_real_functions mu (fun x=>dual_basis hB i (w x)))->
  is_measure_measurable_function mu
    (partial_function_total (fun x=>(w x:real_norm_metric_space hN))) /\
  exists a:R,
    is_measure_integral mu (real_total_integrand (fun x=>N (w x))) a%:E /\
    is_measure_lp_function mu 1
      (partial_function_total (fun x=>(w x:real_norm_metric_space hN))).
Proof.
move=>hCoordinates.
have hMeas:is_measure_measurable_function mu
    (partial_function_total (fun x=>(w x:real_norm_metric_space hN))).
  apply:(@finite_coordinate_field_measurable R X V N hN d b hB mu hMu w)=>i.
  have[c hC]:=hCoordinates i.
  exact:(total_scalar_real_measurable hMu (real_integrand_measurable_scalar_norm hMu hC.1)).
have hAbsolute i:summable_real_functions mu (fun x=>`|dual_basis hB i (w x)|).
  exact:(@summable_real_absolute R X mu hMu _ (hCoordinates i)).
have[a hA]:=choice hAbsolute.
pose majorant:=real_total_integrand
  (fun x=>\sum_i N (b i)*`|dual_basis hB i (w x)|).
have hMajorant:is_measure_summable mu majorant.
  exists (\sum_i N (b i)*a i).
  exact:(@finite_signed_real_combination_integral R X [the eqType of 'I_d]
    mu hMu (index_enum 'I_d)
    (fun i x=>(`|dual_basis hB i (w x)| : real_line_metric R)) a
    (fun i=>N (b i)) (fun i _=>hA i)).
have hNormMeas:=@total_vector_norm_integrand_measurable R X V N hN mu hMu w hMeas.
have hBound:measure_almost_everywhere mu
    (partial_extended_le_locus
      (partial_extended_function_absolute_value (real_total_integrand (fun x=>N (w x))))
      majorant).
  apply:(measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=>x _.
  exists (`|N (w x)|)%:E,(\sum_i N (b i)*`|dual_basis hB i (w x)|)%:E;split.
  - exists (N (w x))%:E;split;first by apply/real_total_integrand_graph.
    by rewrite abse_EFin.
  - split;first by apply/real_total_integrand_graph.
    rewrite lee_fin (ger0_norm (real_seminorm_nonnegative hN.1 (w x))).
    rewrite {1}(@basis_vector_expansion R V d b hB (w x)).
    apply:(le_trans (real_seminorm_sum hN.1 _) _).
    apply:ler_sum=>i _;by rewrite (real_seminorm_scale hN.1) mulrC.
have[c hC]:=(measure_dominated_summable hMu hNormMeas hMajorant hBound).1.
split;first exact:hMeas.
exists c;split;first exact:hC.
exact:(@total_vector_lone_from_norm_integral R X V N hN mu hMu w c
  (@finite_norm_metric_separable R V N hN d b hB) hMeas hC).
Qed.
