(** Giusti (2003), §10.4, pp. 369–370, equations (10.61) and (10.62).
    Realise the variational gradient by the weak first derivatives
    of the limit of the original smooth Dirichlet tests.
    The datum g denotes the signed volume field on the right of (10.61). *)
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
From Giusti2003 Require Import DirichletVolumeGradientSolution DirichletValueLimit.
From Giusti2003 Require Import DirichletPoincareLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVolumeSolution.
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
Variable g : {ffun 'I_k -> V}.
Variables mass rho : R.
Hypotheses (hMass : 0 <= mass) (hMassE : mu setT=mass%:E) (hR : 0 <= rho).
Hypothesis hP : forall phi, inner_norm hValue (Value (values phi)) <= rho * inner_norm hGrad (G phi).

Theorem giusti_10_61_laplace_zero_trace_weak_solution_with_poincare :
  exists (u : X -> Y) (Du : {ffun I -> V}) (phi : nat -> Tests),
    (forall j : 'I_k, L (fun x => u x j) /\ Lim (fun l => norm (fun x => tv (phi l j) x-u x j))) /\
    (forall ij : I, has_weak_derivative hU (gt_one_coordinate_multiindex ij.1)
      (fun x => u x ij.2) (valF (Du ij)) /\
      Lim (fun l => norm (fun x => tv (derive (word ij.1) (phi l ij.2)) x-valF (Du ij) x))) /\
    inner_norm hGrad (Project Du) <= rho*inner_norm hValue (Value g) /\
    (forall U0 : {ffun 'I_k -> V}, (forall j x, valF (U0 j) x = u x j) ->
      inner_norm hValue (Value U0) <= rho*inner_norm hGrad (Project Du)) /\
    forall (theta : Tests), exists a : R,
      It (fun x => \sum_(ij : I) valF (Du ij) x * tv (derive (word ij.1) (theta ij.2)) x) a /\
      It (fun x => \sum_(j < k) valF (g j) x * tv (theta j) x) a.
Proof.
have [Du [hClosure [hNorm hEq]]] := @giusti_10_61_volume_gradient_solution R m k U hU g rho hR hP.
have [phi hPhi] := @giusti_10_15_dirichlet_gradient_sequence R Fields Tests B hGrad (hom_as_linear G)
  (Project Du) hClosure.
have [u hu] := @giusti_10_62_dirichlet_values_from_gradient_limit R m k U hU phi (Project Du) rho hR hP hPhi.
have [hDu _] := @giusti_10_15_gradient_representative_limit R T I mu hm (fun j => lift (phi j)) Du hPhi.
exists u,Du,phi; split; first exact: hu.
split; last first.
  split=> //; split; last exact: hEq.
  move=> U0 hU0.
  have hVal j : Lim (fun l => norm (fun x => valF (values (phi l) j) x-valF (U0 j) x)).
    have e : (fun l x => valF (values (phi l) j) x-valF (U0 j) x) =
        fun l x => tv (phi l j) x-u x j.
      by apply: funext=> l; apply: funext=> x; rewrite giusti_10_61_test_valuesE hU0.
    have eLim : (fun l => (norm (fun x => valF (values (phi l) j) x-valF (U0 j) x))%:E) =
        fun l => (norm (fun x => tv (phi l j) x-u x j))%:E.
      by apply: funext=> l; rewrite (congr1 (fun z => z l) e).
    by rewrite eLim; exact: (hu j).2.
  have hv := @giusti_10_62_projection_limit_from_coordinates R T [the finType of 'I_k] mu hm
    (fun l => values (phi l)) U0 hVal.
  exact: (@giusti_10_62_poincare_at_limit R _ _ _ _ hValue hGrad rho
    (Value U0) (Project Du) (fun l => Value (values (phi l))) (fun l => G (phi l)) hv hPhi (fun l => hP (phi l))).
move=> ij.
pose du := valF (Du ij).
pose u_j l := tv (phi l ij.2).
pose du_j l := tv (derive (word ij.1) (phi l ij.2)).
pose uj x := u x ij.2.
have hDuLim : Lim (fun l => norm (fun x => du_j l x-du x)).
  have he : (fun l => (norm (fun x => valF (lift (phi l) ij) x-valF (Du ij) x))%:E) =
      fun l => (norm (fun x => du_j l x-du x))%:E.
    apply: funext=> l; congr (_%:E); congr (norm _).
    by apply: funext=> x; rewrite giusti_10_15_dirichlet_test_gradient_representativeE.
  by rewrite -he; exact: hDu ij.
split=> //.
have hp : (1:R) < 2 by rewrite ltr1n.
have hLocal f := @gt_7_22_lp_locally_integrable R m U 2 mass f hp hMass hMassE.
have hDuP : L du := @subspace_valP R F S (Du ij).
have hTestL theta := @gt_7_24_smooth_test_lp R m U hU theta 2 (ltW hp).
have hUErr l : L (fun x => u_j l x-uj x) :=
  @total_scalar_lp_subtract R T mu hm (2:R)%:E _ _ (hTestL (phi l ij.2)) (hu ij.2).1.
have hDErr l : L (fun x => du_j l x-du x) :=
  @total_scalar_lp_subtract R T mu hm (2:R)%:E _ _ (hTestL (derive (word ij.1) (phi l ij.2))) hDuP.
have hUCon := @gt_7_4_finite_lp_local_lone_limit R m U 2 mass hp hMass hMassE u_j uj hUErr (hu ij.2).2.
have hDCon := @gt_7_4_finite_lp_local_lone_limit R m U 2 mass hp hMass hMassE du_j du hDErr hDuLim.
have hEach l := @gt_7_22_compact_test_coordinate_weak_derivative R m U hU 2 mass hp hMass hMassE (phi l ij.2) ij.1.
exact: (@gt_7_4_weak_derivative_of_local_lone_limit R m U hU 1%N
  (gt_one_coordinate_multiindex ij.1) uj du u_j du_j (hLocal _ (hu ij.2).1) (hLocal _ hDuP) hUCon hDCon hEach).
Qed.
Theorem giusti_10_61_laplace_zero_trace_weak_solution :
  exists (u : X -> Y) (Du : {ffun I -> V}) (phi : nat -> Tests),
    (forall j : 'I_k, L (fun x => u x j) /\ Lim (fun l => norm (fun x => tv (phi l j) x-u x j))) /\
    (forall ij : I, has_weak_derivative hU (gt_one_coordinate_multiindex ij.1)
      (fun x => u x ij.2) (valF (Du ij)) /\
      Lim (fun l => norm (fun x => tv (derive (word ij.1) (phi l ij.2)) x-valF (Du ij) x))) /\
    inner_norm hGrad (Project Du) <= rho*inner_norm hValue (Value g) /\
    forall (theta : Tests), exists a : R,
      It (fun x => \sum_(ij : I) valF (Du ij) x * tv (derive (word ij.1) (theta ij.2)) x) a /\
      It (fun x => \sum_(j < k) valF (g j) x * tv (theta j) x) a.
Proof.
have [u [Du [phi [hu [hDer [hBound [_ hEq]]]]]]] :=
  giusti_10_61_laplace_zero_trace_weak_solution_with_poincare.
by exists u,Du,phi; split=> //; split=> //; split.
Qed.
End DirichletVolumeSolution.
