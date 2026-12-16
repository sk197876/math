(** Menne (2013), Theorem 3.2, p. 722. The closure of
    compact test gradients gives the zero-trace primitive of the
    strong quadratic gradient limit. *)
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
Import Order.TTheory GRing.Theory Num.Theory.
From Federer Require Import NormClosureBalls MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP CurrentMapDifferential
  EuclideanHomInnerCharts EllipticSystemForms EllipticWeakEquation RadialHolderExtensionPolar.
From GT2001 Require Import SobolevFirstOrderCoordinateTrace SobolevFirstOrderTest SobolevSpaces.
From Giusti2003 Require Import DirichletWeakRealisation BoundaryVectorTestCoordinates.
From Menne2013 Require Import DirichletGradientCoordinateMoments.
From Giusti2003 Require Import DirichletPoincareLimit.
From Federer Require Import ClassOneWeakHarmonic MeasureIntegralUniqueness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletGradientClosureLimit.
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
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation d_theta theta := (@current_map_differential R m k setT theta).
Local Notation Mk f := (is_measure_measurable_function mu (partial_function_total (f : T -> HT))).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation ix := (@coordinate_basis R m).
Local Notation entry F ij := (F (ix ij.1) ij.2).
Local Notation W0 := (@in_zero_trace_sobolev_space R m U hU 1%N 2).

Variables mass rho : R.
Hypotheses (hUM : measure_measurable Leb (U : set T))
  (hMass : 0 <= mass) (hMassE : mu setT=mass%:E) (hR : 0 <= rho).
Hypothesis hP : forall phi, inner_norm hValue (Value (values phi)) <= rho * inner_norm hGrad (G phi).

Theorem menne_3_2_zero_trace_primitive_with_poincare (D : X -> H) b :
  Mk D -> Int (fun x => (NH (D x))^+2) b ->
  (forall e : R, 0 < e -> exists (theta : X -> Y) (a : R),
    is_elliptic_system_test U theta /\ Int (fun x => (NH (d_theta theta x-D x))^+2) a /\
    a < e^+2) ->
  exists (u : X -> Y) a,
    Int (fun x => (inner_norm (@euclidean_inner_productP R k) (u x))^+2) a /\
    a <= rho^+2*b /\
    (forall j, L (fun x => u x j) /\ W0 (fun x => u x j)) /\
    forall ij : I, L (fun x => entry (D x) ij) /\
      has_weak_derivative hU (gt_one_coordinate_multiindex ij.1)
        (fun x => u x ij.2) (fun x => entry (D x) ij).
Proof.
move=> hD hDb hApprox.
have [Dv hDv] := @menne_3_2_quadratic_gradient_coordinate_representatives R T m k mu hm D b hD hDb.
have hClose : @giusti_gradient_closure R Fields Tests B hGrad (hom_as_linear G) (Project Dv).
  apply: (@norm_closure_balls R Fields (inner_norm hGrad) (inner_norm_real_norm hGrad) _ _).2.
  move=> e he.
  have [theta [a [hTheta [hA ha]]]] := hApprox e he.
  have [phi [_ hPhi]] := @giusti_10_5_vector_test_coordinates R m k U hU theta hTheta.
  exists (G phi); split; first by exists phi.
  have hPhi0 (ij : I) x : valF (lift phi ij) x = entry (d_theta theta x) ij.
    by case: ij=> i j; exact: hPhi i j x.
  have h := @menne_3_2_quadratic_gradient_projection_distance R T m k mu hm
    (d_theta theta) D (lift phi) Dv a hPhi0 hDv hA.
  change (inner_norm hGrad (Project (lift phi)-Project Dv) < e).
  rewrite h -(ltr_sqr (sqrtr_ge0 _) (ltW he)).
  have ha0 : 0 <= a.
    have hPos := @total_integral_nonnegative R T mu _ (a%:E) hm (fun x => sqr_ge0 _) hA.
    by move: hPos; rewrite lee_fin.
  by rewrite (sqr_sqrtr ha0).
have [u [phi [hu hGradData]]] :=
  @giusti_10_32_realise_gradient_closure R m k U hU Dv mass rho hMass hMassE hR hP hClose.
have eD (ij : I) : valF (Dv ij)=(fun x => entry (D x) ij) by apply: funext=> x; exact: hDv.
have hL (ij : I) : L (fun x => entry (D x) ij).
  rewrite -eD; exact: (@subspace_valP R F S (Dv ij)).
have hp : (1:R) < 2 := ltr1n R 2.
pose Uv := [ffun j : 'I_k => @subspace_lift R F S (fun x => u x j) (hu j).1].
have eU j x : valF (Uv j) x = u x j by rewrite /Uv ffunE subspace_liftE.
have hVC j : Lim (fun l => norm (fun x => valF (values (phi l) j) x-valF (Uv j) x)).
  have e l : (fun x => valF (values (phi l) j) x-valF (Uv j) x) =
      fun x => tv (phi l j) x-u x j.
    by apply: funext=> x; rewrite giusti_10_61_test_valuesE eU.
  have eLim : (fun l => (norm (fun x => valF (values (phi l) j) x-valF (Uv j) x))%:E) =
      fun l => (norm (fun x => tv (phi l j) x-u x j))%:E.
    by apply: funext=> l; rewrite (e l).
  by rewrite eLim; exact: (hu j).2.
have hDC ij : Lim (fun l => norm (fun x => valF (lift (phi l) ij) x-valF (Dv ij) x)).
  have e l : (fun x => valF (lift (phi l) ij) x-valF (Dv ij) x) =
      fun x => tv (derive (word ij.1) (phi l ij.2)) x-valF (Dv ij) x.
    by apply: funext=> x; rewrite giusti_10_15_dirichlet_test_gradient_representativeE.
  have eLim : (fun l => (norm (fun x => valF (lift (phi l) ij) x-valF (Dv ij) x))%:E) =
      fun l => (norm (fun x => tv (derive (word ij.1) (phi l ij.2)) x-valF (Dv ij) x))%:E.
    by apply: funext=> l; rewrite (e l).
  by rewrite eLim; exact: (hGradData ij).2.
have hValueLim := @giusti_10_62_projection_limit_from_coordinates R T [the finType of 'I_k] mu hm
  (fun l => values (phi l)) Uv hVC.
have hGradLim := @giusti_10_62_projection_limit_from_coordinates R T I mu hm (fun l => lift (phi l)) Dv hDC.
have hPoinc := @giusti_10_62_poincare_at_limit R _ _ _ _ hValue hGrad rho
  (Value Uv) (Project Dv) (fun l => Value (values (phi l))) (fun l => G (phi l))
  hValueLim hGradLim (fun l => hP (phi l)).
pose q := inner_norm hGrad (Project Dv).
pose c := inner_norm hValue (Value Uv).
have hQ := @giusti_ltwo_field_norm_integral R T I mu hm Dv.
have eSq : (fun x : T => \sum_(ij : I) (valF (Dv ij) x)^+2) = (fun x : T => (NH (D x))^+2).
  apply: funext=> x; rewrite elliptic_hom_norm_square pair_bigA.
  by apply: eq_bigr=> -[i j] _; rewrite hDv.
have eqQ : q^+2=b.
  rewrite eSq in hQ.
  exact: EFin_inj (measure_integral_unique hQ hDb).
have hC := @giusti_ltwo_field_norm_integral R T [the finType of 'I_k] mu hm Uv.
have eVal : (fun x : T => \sum_(j < k) (valF (Uv j) x)^+2) =
    (fun x : T => (inner_norm (@euclidean_inner_productP R k) (u x))^+2).
  apply: funext=> x; rewrite inner_norm_sqr /euclidean_inner_product.
  by apply: eq_bigr=> j _; rewrite eU expr2.
rewrite eVal in hC.
exists u,(c^+2); split; first exact hC.
split.
  rewrite -eqQ -exprMn (ler_sqr (inner_norm_nonnegative hValue _) (mulr_ge0 hR (inner_norm_nonnegative hGrad _))).
  exact hPoinc.
split; last by move=> ij; split; [exact: hL|rewrite -eD; exact: (hGradData ij).1].
move=> j; split; first exact: (hu j).1.
pose p l := phi l j.
pose A l i := tv (derive (word i) (p l)).
apply: (@gt_7_22_zero_trace_from_coordinate_approximations R m U hU hUM 2 mass
  (fun x => u x j) (fun i x => D x (ix i) j) p A hp hMass hMassE (hu j).1).
- move=> i; split.
  + have e := eD (i,j).
    by change ((valF (Dv (i,j)))=(fun x => D x (ix i) j)) in e; rewrite -e; exact: (hGradData (i,j)).1.
  exact: (hL (i,j)).
- move=> l i; split.
  + exact: (@gt_7_22_compact_test_coordinate_weak_derivative_lone R m U hU (p l) i).
  exact: (@gt_7_24_smooth_test_lp R m U hU (derive (word i) (p l)) 2 (ltW hp)).
- exact: (hu j).2.
move=> i.
have e := eD (i,j).
change ((valF (Dv (i,j)))=(fun x => D x (ix i) j)) in e.
have h := (hGradData (i,j)).2.
by rewrite e in h.
Qed.
Theorem menne_3_2_zero_trace_primitive_of_gradient_limit (D : X -> H) b :
  Mk D -> Int (fun x => (NH (D x))^+2) b ->
  (forall e : R, 0 < e -> exists (theta : X -> Y) (a : R),
    is_elliptic_system_test U theta /\ Int (fun x => (NH (d_theta theta x-D x))^+2) a /\
    a < e^+2) ->
  exists u : X -> Y,
    (forall j, L (fun x => u x j) /\ W0 (fun x => u x j)) /\
    forall ij : I, L (fun x => entry (D x) ij) /\
      has_weak_derivative hU (gt_one_coordinate_multiindex ij.1)
        (fun x => u x ij.2) (fun x => entry (D x) ij).
Proof.
move=> hD hb hA.
have [u [a [_ [_ hu]]]] := menne_3_2_zero_trace_primitive_with_poincare hD hb hA.
by exists u.
Qed.
End DirichletGradientClosureLimit.
