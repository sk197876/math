(** Giusti (2003), Theorem 10.5, p. 354. The single quadratic
    norm of a pair of value and gradient fields is the sum of
    their actual squared integrals. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm Hom ModuleQuotient SubspaceCarrier
  EuclideanCoordinateMetric EuclideanLebesgueDimensions FieldCoordinateFunctional RadialHolderExtensionPolar
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic ClassOneWeakHarmonic
  PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient
  SquareIntegrableFields FiniteHilbertProduct DirichletGradientRepresentatives
  BoundaryScalarProjectionMoment BoundaryQuotientComponentBound.
From Giusti2003 Require Import DirichletValueGradientEmbedding.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletValueGradientFields.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable U : set X.
Local Notation mu := (measure_restrict Leb (U : set E)).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set E)).
Local Notation F := (GRing.Lmodule.clone R (E -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R E mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation Q := (@module_quotient R V (@giusti_ltwo_null_subspace R E mu hm)).
Local Notation hq := (@giusti_ltwo_quotient_inner_product R E mu hm).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R E mu hm).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation J := [the finType of ('I_k + ('I_m * 'I_k))%type].
Local Notation pf := (@giusti_ltwo_field_projection R E J mu hm).
Local Notation hJ := (@giusti_product_inner_product R Q J Bq hq).
Local Notation N := (inner_norm hJ).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation combine := (@giusti_10_5_value_gradient_coordinates R m k U).

Lemma giusti_10_5_value_gradient_coordinates_subtract
    (v w : {ffun 'I_k -> V}) (F0 G0 : {ffun I -> V}) :
  combine v F0-combine w G0 = combine (v-w) (F0-G0).
Proof.
by apply/ffunP=> j; case: j=> [k0|i]; rewrite /giusti_10_5_value_gradient_coordinates !ffunE.
Qed.

Theorem giusti_10_5_value_gradient_norm_square (v : {ffun 'I_k -> V}) (F0 : {ffun I -> V})
    (u : X -> Y) (Du : X -> H) a b :
  (forall j x, valF (v j) x=u x j) ->
  (forall i j x, valF (F0 (i,j)) x=Du x (e i) j) ->
  Int (fun x => (NY (u x))^+2) a -> Int (fun x => (NH (Du x))^+2) b ->
  (N (pf (combine v F0)))^+2 = a+b.
Proof.
move=> hV hF hA hB.
have hSum := @real_total_integral_add R E mu hm _ _ _ _ hA hB.
have hField := @giusti_ltwo_field_norm_integral R E J mu hm (combine v F0).
have eBoth :
    (fun x => \sum_(j : J) (valF (combine v F0 j) x)^+2) =
    (fun x => (NY (u x))^+2 + (NH (Du x))^+2).
  apply: funext=> x; rewrite big_sumType.
  congr (_+_).
  - rewrite inner_norm_sqr /euclidean_inner_product.
    by apply: eq_bigr=> j _; rewrite /giusti_10_5_value_gradient_coordinates ffunE hV expr2.
  rewrite elliptic_hom_norm_square pair_bigA.
  by apply: eq_bigr=> -[i j] _; rewrite /giusti_10_5_value_gradient_coordinates ffunE hF.
by rewrite eBoth in hField; exact: EFin_inj (measure_integral_unique hField hSum).
Qed.

Local Notation YT := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation HT := (inner_metric_space (@euclidean_hom_inner_productP R m k)).
Local Notation M V0 f := (is_measure_measurable_function mu (partial_function_total (f : E -> V0))).
Local Notation L := (total_scalar_lp mu (2:R)%:E).

Theorem giusti_10_5_actual_value_gradient_coordinates (u : X -> Y) (Du : X -> H) a b :
  M YT u -> Int (fun x => (NY (u x))^+2) a -> M HT Du -> Int (fun x => (NH (Du x))^+2) b ->
  exists (v : {ffun 'I_k -> V}) (F0 : {ffun I -> V}),
    (forall j x, valF (v j) x=u x j) /\
    (forall i j x, valF (F0 (i,j)) x=Du x (e i) j) /\
    (N (pf (combine v F0)))^+2 = a+b.
Proof.
move=> hu ha hF hb.
have huj j : L (fun x => u x j).
  pose p := @field_coordinate_functional R k j.
  have hBound y : `|p y| <= NY y := @euclidean_coordinate_norm_bound R k j y.
  have [d [_ [_ hL]]] := @giusti_10_3_scalar_projection_square R E Y _
    (@euclidean_inner_productP R k) mu hm p (hom_linear p) hBound u a hu ha.
  exact: hL.
have hb0 : 0 <= b.
  have h0 := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (NH (Du x))) hb.
  by rewrite lee_fin in h0.
have hFij (ij : I) : L (fun x => Du x (e ij.1) ij.2).
  exact: (@giusti_10_3_square_moment_entry_bound R E m k mu hm Du hF b (Num.sqrt b)
    ij.1 ij.2 (sqrtr_ge0 _) hb ltac:(by rewrite sqr_sqrtr)).1.
pose v : {ffun 'I_k -> V} := [ffun j => @subspace_lift R F S (fun x => u x j) (huj j)].
pose F0 : {ffun I -> V} := [ffun ij => @subspace_lift R F S (fun x => Du x (e ij.1) ij.2) (hFij ij)].
have hV0 j x : valF (v j) x=u x j by rewrite /v ffunE subspace_liftE.
have hF0 i j x : valF (F0 (i,j)) x=Du x (e i) j by rewrite /F0 ffunE subspace_liftE.
exists v,F0; split=> //; split=> //.
exact: (@giusti_10_5_value_gradient_norm_square v F0 u Du a b hV0 hF0 ha hb).
Qed.
End DirichletValueGradientFields.
