(** Giusti (2003), section 10.2, proof of (10.33).
    Express the Poincaré estimate on the actual vector tests and
    their differentials as an inequality of quadratic moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormInequalities Hom FiniteCoordinates
  EllipticSystemForms EllipticSymbolOperator CurrentMapDifferential
  EuclideanBallVolume RealPower HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  TopologicalBorel ModuleQuotient SubspaceCarrier ClassOneWeakHarmonic
  MeasurableFunctionUP PartialFunctionBasic TotalScalarLpUP.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient
  SquareIntegrableFields FiniteHilbertProduct DirichletTestPoincare BoundaryVectorTestCoordinates
  DirichletVolumeFunctional DirichletTestGradientEmbedding DirichletEuclideanMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletPhysicalTestPoincare.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (inner_norm hX) U x.
Hypothesis hB : borel_set (U : set E).
Local Notation mu := (measure_restrict Leb (U : set E)).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set E)).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation I0 := [the finType of 'I_k].
Local Notation F := (GRing.Lmodule.clone R (E -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R E mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation Q := (@module_quotient R V (@giusti_ltwo_null_subspace R E mu hm)).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R E mu hm).
Local Notation hq := (@giusti_ltwo_quotient_inner_product R E mu hm).
Local Notation n J P := (inner_norm (@giusti_product_inner_product R Q J Bq hq) P).
Local Notation pr J := (@giusti_ltwo_field_projection R E J mu hm).
Local Notation value := (@giusti_10_61_test_values R m k U hU).
Local Notation grad := (@giusti_10_15_dirichlet_test_gradient_representative R m k U hU).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation YT := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation HT := (inner_metric_space (@euclidean_hom_inner_productP R m k)).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variable mass : R.
Hypotheses (hDim : (0 < m)%N) (hMass : 0 < mass) (hVol : Leb U = mass%:E).
Local Notation rho := (real_power (mass/(@euclidean_unit_ball_volume R m)) (m%:R)^-1).

Theorem giusti_10_33_physical_test_poincare (f : X -> Y) :
  is_elliptic_system_test U f ->
  M YT f /\ M HT (D f) /\
  exists a b, Int (fun x => (NY (f x))^+2) a /\ Int (fun x => (NH (D f x))^+2) b /\
    0 <= a /\ 0 <= b /\ Num.sqrt a <= rho * Num.sqrt b.
Proof.
move=> hf.
have [phi [hV hG]] := @giusti_10_5_vector_test_coordinates R m k U hU f hf.
split.
- apply: (@giusti_10_61_euclidean_value_measurable R E k mu hm f)=> j.
  have h := @subspace_valP R F S (value phi j).
  suff e : (fun x => f x j) = valF (value phi j) by rewrite e; exact: h.2.1.
  by apply: funext=> x; rewrite hV.
split.
- apply: (@giusti_10_61_euclidean_gradient_measurable R E m k mu hm (D f))=> [[i j]].
  have h := @subspace_valP R F S (grad phi (i,j)).
  suff e : (fun x => D f x (@coordinate_basis R m i) j) = valF (grad phi (i,j))
    by rewrite e; exact: h.2.1.
  by apply: funext=> x; rewrite hG.
pose c := n I0 (pr I0 (value phi)).
pose d := n I (pr I (grad phi)).
have hc : 0 <= c := inner_norm_nonnegative _ _.
have hd : 0 <= d := inner_norm_nonnegative _ _.
exists (c^+2),(d^+2); split.
- have hv := @giusti_ltwo_field_norm_integral R E I0 mu hm (value phi).
  apply: (measure_integral_graph_equivalent _ hv)=> x z.
  rewrite !real_total_integrand_graph inner_norm_sqr /euclidean_inner_product.
  suff -> : (\sum_(j < k) f x j*f x j) = \sum_(j < k) (valF (value phi j) x)^+2 by [].
  by apply: eq_bigr=> j _; rewrite hV expr2.
split.
- have hg := @giusti_ltwo_field_norm_integral R E I mu hm (grad phi).
  apply: (measure_integral_graph_equivalent _ hg)=> x z.
  rewrite !real_total_integrand_graph elliptic_hom_norm_square pair_bigA.
  suff -> : (\sum_(ij : I) (D f x (@coordinate_basis R m ij.1) ij.2)^+2) =
      \sum_(ij : I) (valF (grad phi ij) x)^+2 by [].
  by apply: eq_bigr=> -[i j] _ /=; rewrite hG.
split; first exact: sqr_ge0 _.
split; first exact: sqr_ge0 _.
rewrite !sqrtr_sqr (ger0_norm hc) (ger0_norm hd).
exact: (@giusti_10_62_poincare_on_actual_tests R m k U hU hB mass hDim hMass hVol phi).
Qed.
End DirichletPhysicalTestPoincare.
