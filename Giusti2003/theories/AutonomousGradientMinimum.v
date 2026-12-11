(** Giusti (2003), Theorem 4.6, pp. 131–133.
    Minimise in the affine space of actual gradients. The
    closed test gradients have zero-trace Sobolev representatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP SymmetricMonomialTuples Distributions DistributionIteratedDerivative
  ModuleQuotient SubspaceCarrier TotalScalarLpUP TotalScalarLpLattice TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  ExtendedRealOrderLimit.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevCompactTestLp
  SobolevLocalIntegrability SobolevLpWeakClosure WeakDerivative.
From GT2001 Require Import SobolevCompactTestDerivative.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct HilbertGradientClosure.
From Giusti2003 Require Import DirichletTestGradientEmbedding DirichletVolumeFunctional DirichletGradientApproximationSequence DirichletGradientRepresentatives.
From Giusti2003 Require Import DirichletValueLimit.
From Federer Require Import NormMetric LipschitzBasic NormMetricScaleContinuity.
From Giusti2003 Require Import ConvexDirectMethod.
From Giusti2003 Require Import DirichletWeakRealisation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AutonomousGradientMinimum.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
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
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation derive := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation word i := (symmetric_monomial_tuple (@coordinate_basis R m) (gt_one_coordinate_multiindex i)).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation Tests := (GRing.Lmodule.clone R {ffun 'I_k -> DT} _).
Local Notation F := (GRing.Lmodule.clone R (T -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R T mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation Q := (@module_quotient R V (@giusti_ltwo_null_subspace R T mu hm)).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R T mu hm).
Local Notation hq := (@giusti_ltwo_quotient_inner_product R T mu hm).
Local Notation Fields := (GRing.Lmodule.clone R {ffun I -> Q} _).
Local Notation B := (@giusti_product_pairing R Q I Bq).
Local Notation hGrad := (@giusti_product_inner_product R Q I Bq hq).
Local Notation hValue := (@giusti_product_inner_product R Q [the finType of 'I_k] Bq hq).
Local Notation Value := (@giusti_ltwo_field_projection R T [the finType of 'I_k] mu hm).
Local Notation Project := (@giusti_ltwo_field_projection R T I mu hm).
Local Notation G := (@giusti_10_15_dirichlet_gradient_embedding R m k U hU).
Local Notation values := (@giusti_10_61_test_values R m k U hU).
Local Notation lift := (@giusti_10_15_dirichlet_test_gradient_representative R m k U hU).
Local Notation norm := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Local Notation W := (@giusti_gradient_closure R Fields Tests B hGrad (hom_as_linear G)).
Local Notation N := (inner_norm hGrad).
Variables (g : {ffun I -> V}) (Energy : Fields -> R).
Variables mass rho : R.
Hypotheses (hMass : 0 <= mass) (hMassE : mu setT=mass%:E) (hR : 0 <= rho).
Hypothesis hP : forall phi, inner_norm hValue (Value (values phi)) <= rho * N (G phi).

(** Source for [giusti_4_6_minimizing_sobolev_gradient]:
    the Dirichlet class described after Giusti's Theorem 4.6.
    Realise the closed-gradient minimizer by its Sobolev difference
    from the boundary data. *)
Theorem giusti_4_6_minimizing_sobolev_gradient :
  (exists low : R, forall v, W v -> low <= Energy (Project g+v)) ->
  (forall a : R, exists C : R, 0 <= C /\
    forall v, W v -> Energy (Project g+v) <= a -> N v <= C) ->
  (forall u, exists l : Fields, forall v, Energy u + B l (v-u) <= Energy v) ->
  exists (u : X -> Y) (Du : {ffun I -> V}) (phi : nat -> Tests),
    (forall j : 'I_k, L (fun x => u x j) /\ Lim (fun l => norm (fun x => tv (phi l j) x-u x j))) /\
    (forall ij : I, has_weak_derivative hU (gt_one_coordinate_multiindex ij.1)
      (fun x => u x ij.2) (valF (Du ij)) /\
      Lim (fun l => norm (fun x => tv (derive (word ij.1) (phi l ij.2)) x-valF (Du ij) x))) /\
    W (Project Du) /\
    forall v, W v -> Energy (Project g+Project Du) <= Energy (Project g+v).
Proof.
move=> hLow hCoer hSupport.
pose T1 := inner_metric_space hGrad.
pose T2 := real_norm_metric_space (inner_norm_real_norm hGrad).
have hIdentity : continuous (fun x : T1 => (x : T2)).
  apply: (@metric_fixed_lipschitz_continuous R T1 T2 (fun x=>x) 1 ler01)=> x y.
  by rewrite mul1r inner_metric_distanceE real_norm_metric_distanceE.
have hClosed : closed (W : set T2) by exact: closed_closure.
have hClosed1 : closed (W : set T1).
  exact: (continuous_closedP _).1 hIdentity _ hClosed.
have hH := @giusti_ltwo_field_hilbert R T I mu hm.
have [w [hW hMin]] := @giusti_4_6_autonomous_dirichlet_minimum R Fields B hGrad hH
  Energy W hClosed1 (Project g) hLow hCoer hSupport.
pose Du := [ffun i => repr (w i)].
have hRep : Project Du = w.
  apply/ffunP=> i.
  by rewrite /giusti_ltwo_field_projection /Du !ffunE quotient_projection_surjective.
have hDu : W (Project Du) by rewrite hRep.
have [u [phi [hu hgrad]]] :=
  @giusti_10_32_realise_gradient_closure R m k U hU Du mass rho hMass hMassE hR hP hDu.
exists u,Du,phi; split; first exact hu.
split; first exact hgrad.
split; first exact hDu.
by rewrite hRep.
Qed.
End AutonomousGradientMinimum.
