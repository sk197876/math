(** Giusti (2003), §10.4, pp. 369–370, equation (10.61).
    Construct the signed volume functional on smooth vector tests
    and bound it in the gradient norm using zero-trace Poincaré. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness InnerProductUP RealNormUP NormMetric
  NormDifferentialUP EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP Distributions SmoothTestEvaluation ModuleQuotient SubspaceCarrier.
From GT2001 Require Import SobolevCompactTestLp.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient
  SquareIntegrableFields FiniteHilbertProduct.
From Giusti2003 Require Import DirichletTestGradientEmbedding.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVolumeFunctional.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set T)).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation Tests := (GRing.Lmodule.clone R {ffun 'I_k -> DT} _).
Local Notation F := (GRing.Lmodule.clone R (T -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R T mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation Q := (@module_quotient R V (@giusti_ltwo_null_subspace R T mu hm)).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R T mu hm).
Local Notation hq := (@giusti_ltwo_quotient_inner_product R T mu hm).
Local Notation ValuePair := (@giusti_product_pairing R Q [the finType of 'I_k] Bq).
Local Notation hValue := (@giusti_product_inner_product R Q [the finType of 'I_k] Bq hq).
Local Notation hGrad := (@giusti_product_inner_product R Q I Bq hq).
Local Notation Project := (@giusti_ltwo_field_projection R T [the finType of 'I_k] mu hm).
Local Notation G := (@giusti_10_15_dirichlet_gradient_embedding R m k U hU).

Local Lemma giusti_10_61_test_value_lp (theta : DT) : S (tv theta).
Proof.
have h : (1:R) <= 2 by rewrite ler1n.
exact: (@gt_7_24_smooth_test_lp R m U hU theta 2 h).
Qed.

Definition giusti_10_61_test_values (phi : Tests) : {ffun 'I_k -> V} :=
  [ffun j => @subspace_lift R F S (tv (phi j)) (giusti_10_61_test_value_lp (phi j))].
Local Notation lift := giusti_10_61_test_values.

Lemma giusti_10_61_test_valuesE (phi : Tests) (j : 'I_k) : valF (lift phi j) = tv (phi j).
Proof. by rewrite /lift ffunE subspace_liftE. Qed.

Variable g : {ffun 'I_k -> V}.
Local Definition giusti_10_61_volume_value (phi : Tests) : R^o := ValuePair (Project g) (Project (lift phi)).

Lemma giusti_10_61_test_values_linear : linear lift.
Proof.
move=> a phi psi.
  apply/ffunP=> j; apply: val_inj.
  change (valF (lift (a*:phi+psi) j) = valF ((a*:lift phi+lift psi) j)).
  have e : (a*:lift phi+lift psi) j = a*:lift phi j+lift psi j by rewrite !ffunE.
  rewrite e (@giusti_10_61_test_valuesE (a*:phi+psi) j).
  rewrite (linearP valF).
  change (tv ((a*:phi+psi) j) = a*:valF (lift phi j)+valF (lift psi j)).
  rewrite (@giusti_10_61_test_valuesE phi j) (@giusti_10_61_test_valuesE psi j).
  have ep : (a*:phi+psi) j = a*:phi j+psi j by rewrite !ffunE.
  rewrite ep.
  exact: (@smooth_test_values_linear R X R^o NX NS GX GS U DS ev hS a (phi j) (psi j)).
Qed.

Lemma giusti_10_61_test_value_projection_linear : linear (fun phi => Project (lift phi)).
Proof.
move=> a phi psi.
rewrite (giusti_10_61_test_values_linear a phi psi); apply/ffunP=> j.
by rewrite /giusti_ltwo_field_projection !ffunE linearP.
Qed.

Local Lemma giusti_10_61_volume_value_linear : linear giusti_10_61_volume_value.
Proof.
move=> a phi psi.
rewrite /giusti_10_61_volume_value (giusti_10_61_test_value_projection_linear a phi psi).
exact: ((inner_bilinear hValue).2 (Project g) a (Project (lift phi)) (Project (lift psi))).
Qed.

Definition giusti_10_61_volume_load : Hom Tests R^o :=
  @HomMap R Tests R^o _ (introT (asboolP _) giusti_10_61_volume_value_linear).

Theorem giusti_10_61_volume_load_integral (phi : Tests) :
  is_measure_integral mu (real_total_integrand (fun x => \sum_(j < k) valF (g j) x * tv (phi j) x))
    (giusti_10_61_volume_load phi)%:E.
Proof.
have h := @giusti_ltwo_field_pairing_integral R T [the finType of 'I_k] mu hm g (lift phi).
have e : (fun x => \sum_(j < k) valF (g j) x * valF (lift phi j) x) =
    fun x => \sum_(j < k) valF (g j) x * tv (phi j) x.
  by apply: funext=> x; apply: eq_bigr=> j _; rewrite giusti_10_61_test_valuesE.
by rewrite e in h.
Qed.

Theorem giusti_10_61_volume_load_gradient_bound (rho : R) :
  (forall phi, inner_norm hValue (Project (lift phi)) <= rho * inner_norm hGrad (G phi)) ->
  forall phi, `|giusti_10_61_volume_load phi| <= (rho*inner_norm hValue (Project g))*inner_norm hGrad (G phi).
Proof.
move=> hP phi.
apply: le_trans (@inner_cauchy R _ ValuePair hValue (Project g) (Project (lift phi))) _.
rewrite -mulrA mulrCA.
exact: (@ler_wpM2l R (inner_norm hValue (Project g)) (inner_norm_nonnegative _ _) _ _ (hP phi)).
Qed.
End DirichletVolumeFunctional.
