(** Giusti (2003), Theorem 10.5, p. 354. The recovered weak
    cluster representatives are measurable with actual quadratic
    moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology Hom RealNormUP
  HilbertFormCompactness NormDifferentialUP Distributions CurrentMapDifferential EllipticSystemForms
  EllipticSymbolOperator ClassOneWeakHarmonic ModuleQuotient SubspaceCarrier MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP MeasurableFunctionUP PartialFunctionBasic TotalScalarLpUP NormMetric.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct DirichletEuclideanMeasurability DirichletValueGradientEmbedding DirichletValueGradientFields.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTraceFieldMoments.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set E)).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set E)).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation F := (GRing.Lmodule.clone R (E -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R E mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation Z := (@giusti_ltwo_null_subspace R E mu hm).
Local Notation Q := (@module_quotient R V Z).
Local Notation hq := (@giusti_ltwo_quotient_inner_product R E mu hm).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R E mu hm).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation J := [the finType of ('I_k + ('I_m * 'I_k))%type].
Local Notation pf := (@giusti_ltwo_field_projection R E J mu hm).
Local Notation hJ := (@giusti_product_inner_product R Q J Bq hq).
Local Notation N := (inner_norm hJ).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation combine := (@giusti_10_5_value_gradient_coordinates R m k U).

Local Notation YT := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation HT := (inner_metric_space (@euclidean_hom_inner_productP R m k)).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation MS f := (is_measure_measurable_function mu (total_scalar_function f)).

Theorem giusti_10_5_joined_field_moments (v : {ffun 'I_k -> V}) (F0 : {ffun I -> V}) (u : X -> Y) (Du : X -> H) :
  (forall j x, valF (v j) x=u x j) ->
  (forall i j x, valF (F0 (i,j)) x=Du x (e i) j) ->
  exists a b, M YT u /\ Int (fun x => (NY (u x))^+2) a /\
    M HT Du /\ Int (fun x => (NH (Du x))^+2) b /\
    (N (pf (combine v F0)))^+2=a+b.
Proof.
move=> hV hF.
have hScalar (f : V) : MS (valF f).
  have h := @subspace_valP R F S f.
  exact: h.2.1.
have hu : M YT u.
  apply: (@giusti_10_61_euclidean_value_measurable R E k mu hm u)=> j.
  have eU : (fun x => u x j) = valF (v j) by apply: funext=> x; rewrite hV.
  by rewrite eU; exact: hScalar.
have hd : M HT Du.
  apply: (@giusti_10_61_euclidean_gradient_measurable R E m k mu hm Du)=> -[i j].
  have eD : (fun x => Du x (e i) j) = valF (F0 (i,j)) by apply: funext=> x; rewrite hF.
  by rewrite eD; exact: hScalar.
have hV0 := @giusti_ltwo_field_norm_integral R E [the finType of 'I_k] mu hm v.
have hF0 := @giusti_ltwo_field_norm_integral R E I mu hm F0.
have eU : (fun x => \sum_(j < k) (valF (v j) x)^+2) = fun x => (NY (u x))^+2.
  apply: funext=> x; rewrite inner_norm_sqr /euclidean_inner_product.
  by apply: eq_bigr=> j _; rewrite hV expr2.
have eF : (fun x => \sum_(ij : I) (valF (F0 ij) x)^+2) = fun x => (NH (Du x))^+2.
  apply: funext=> x; rewrite elliptic_hom_norm_square pair_bigA.
  by apply: eq_bigr=> -[i j] _; rewrite hF.
rewrite eU in hV0; rewrite eF in hF0.
have hN := @giusti_10_5_value_gradient_norm_square R m k U v F0 u Du _ _ hV hF hV0 hF0.
eexists _,_; split; first exact hu.
split; first exact hV0.
split; first exact hd.
split; [exact hF0|exact hN].
Qed.
End BoundaryTraceFieldMoments.
