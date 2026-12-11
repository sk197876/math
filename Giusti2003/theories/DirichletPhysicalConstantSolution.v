(** Giusti (2003), Proposition 10.2. The constant-coefficient
    zero-trace solution has actual weak first derivatives and
    compact smooth approximants. Its gradient energy is bounded
    by the divergence and volume moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP SymmetricMonomialTuples Distributions DistributionIteratedDerivative
  ModuleQuotient SubspaceCarrier TotalScalarLpUP TotalScalarLpLattice TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  ExtendedRealOrderLimit EuclideanBallVolume RealPower TopologicalBorel
  EuclideanHomInnerCharts Hom CurrentMapDifferential EllipticSystemForms
  PartialFunctionBasic MeasurableFunctionUP MeasurableAlmostModification
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality AdmissibleDeformationRectifiableRestriction.
From mathcomp Require Import ring.
From Federer Require Import SymmetricForms EllipticSymbolOperator BorelRegularMeasureUP
  ClassOneWeakHarmonic MeasureIntegralGraphEquivalence.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevCompactTestLp
  SobolevLocalIntegrability SobolevLpWeakClosure WeakDerivative.
From GT2001 Require Import SobolevCompactTestDerivative.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct HilbertGradientClosure.
From Giusti2003 Require Import DirichletTestGradientEmbedding DirichletVolumeFunctional DirichletGradientApproximationSequence DirichletGradientRepresentatives.
From Giusti2003 Require Import DirichletConstantGradientSolution DirichletWeakRealisation
  DirichletConstantVectorEquation.
From Giusti2003 Require Import DirichletTestPoincare SquareIntegrableFields.
From Giusti2003 Require Import DirichletVectorApproximation DirichletVectorTestAssembly DirichletGradientAssembly DirichletPhysicalEnergy
  DirichletEuclideanMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletPhysicalConstantSolution.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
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
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation HT := (inner_metric_space (@euclidean_hom_inner_productP R m k)).
Local Notation YT := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation MF E f := (@is_measure_measurable_function R T [the topologicalType of E]
  mu (partial_function_total (f : T -> E))).
Local Notation d theta := (@current_map_differential R m k U theta).
Local Notation d0 theta := (@current_map_differential R m k setT theta).
Local Notation e := (@coordinate_basis R m).
Variables (A : S_m H R^o 2) (c : R).
Hypotheses (hc : 0 < c) (hStrong : @is_strong_ellipticity_bound R m k A c).
Variables (f : X -> H) (g : X -> Y).
Hypotheses (hF : forall ij : I, L (fun x => f x (e ij.1) ij.2))
  (hG : forall j : 'I_k, L (fun x => g x j)).
Variable mass : R.
Hypotheses (hDim : (0 < m)%N) (hMass : 0 < mass) (hVol : Leb U = mass%:E)
  (hUmeas : borel_set (U : set T)).
Local Notation rho := (real_power (mass/(@euclidean_unit_ball_volume R m)) (m%:R)^-1).

Theorem giusti_10_32_physical_constant_solution :
  exists (u : X -> Y) (Du : X -> H) (theta : nat -> X -> Y),
    MF YT u /\ MF HT Du /\ (exists c : R, It (fun x => (NY (u x))^+2) c) /\
    (forall ij : I, has_weak_derivative hU (gt_one_coordinate_multiindex ij.1)
      (fun x => u x ij.2) (fun x => Du x (e ij.1) ij.2)) /\
    (forall h, is_elliptic_system_test U h -> exists a : R,
      It (fun x => elliptic_form_value A (Du x) (d0 h x)) a /\
      It (fun x => dotH (f x) (d0 h x)+dotY (g x) (h x)) a) /\
    (exists a b d : R, It (fun x => (NH (Du x))^+2) a /\
      It (fun x => (NH (f x))^+2) b /\ It (fun x => (NY (g x))^+2) d /\
      a <= (2*(c^-1)^+2)*(b+rho^+2*d)) /\
    (forall l, is_elliptic_system_test U (theta l)) /\
    (exists a b : nat -> R,
      (forall l, MF YT (fun x => theta l x-u x) /\ It (fun x => (NY (theta l x-u x))^+2) (a l)) /\
      (forall l, MF HT (fun x => d0 (theta l) x-Du x) /\ It (fun x => (NH (d0 (theta l) x-Du x))^+2) (b l)) /\ Lim a /\ Lim b).
Proof.
pose F0 : {ffun I -> V} := [ffun ij => @subspace_lift R F S (fun x => f x (e ij.1) ij.2) (hF ij)].
have fE x (ij : I) : valF (F0 ij) x = f x (e ij.1) ij.2 by rewrite /F0 ffunE subspace_liftE.
pose G : {ffun 'I_k -> V} := [ffun j => @subspace_lift R F S (fun x => g x j) (hG j)].
have gE x j : valF (G j) x = g x j by rewrite /G ffunE subspace_liftE.

have hR : 0 <= rho := real_power_nonnegative _ _.
have hMassE : mu setT=mass%:E by rewrite /measure_restrict setIT hVol.
have hP := @giusti_10_62_poincare_on_actual_tests R m k U hU hUmeas mass hDim hMass hVol.
have hUM := @borel_regular_borel_measurable R T Leb (euclidean_lebesgue_is_measure R m)
  (euclidean_lebesgue_borel_regular R m) U hUmeas.
have [P [hP0 [hBound hWeak]]] := @giusti_10_32_constant_gradient_solution R m k U hU A c hc hUM hStrong F0 G rho hR hP.
have [u [p [hu hDer]]] := @giusti_10_32_realise_gradient_closure R m k U hU P mass rho
  (ltW hMass) hMassE hR hP hP0.
pose Fc x i j := valF (P (i,j)) x.
pose Du x := @giusti_10_61_assemble_gradient R m k (Fc x).
pose theta l := @giusti_10_61_assemble_vector_test R m k U hU (p l).
have hL0 (i : I) : L (fun x => Fc x i.1 i.2) := @subspace_valP R F S (P (i.1,i.2)).
have eD i j : (fun x => Du x (e i) j) = fun x => Fc x i j.
  by apply: funext=> x; rewrite /Du giusti_10_61_assembled_gradientE.
exists u,Du,theta; split.
- apply: (@giusti_10_61_euclidean_value_measurable R T k mu hm u)=> j.
  exact: (hu j).1.2.1.
split.
- apply: (@giusti_10_61_euclidean_gradient_measurable R T m k mu hm Du)=> i.
  by rewrite eD; exact: (hL0 i).2.1.
split.
- pose U0 : {ffun 'I_k -> V} := [ffun j => @subspace_lift R F S (fun x => u x j) (hu j).1].
  have h := @giusti_ltwo_field_norm_integral R T [the finType of 'I_k] mu hm U0.
  have eU : (fun x : X => (NY (u x))^+2) = fun x => \sum_(j < k) (valF (U0 j) x)^+2.
    apply: funext=> x; rewrite inner_norm_sqr /euclidean_inner_product.
    by apply: eq_bigr=> j _; rewrite /U0 ffunE subspace_liftE expr2.
  by eexists; rewrite eU; exact: h.
split.
- move=> [i j] /=.
  by rewrite eD; exact: (hDer (i,j)).1.
split.
- apply: (@giusti_10_32_constant_vector_equation R m k U hU A f g Fc)=> q.
  have [a [ha hb]] := hWeak q.
  exists a; split; first exact: ha.
  apply: (measure_integral_graph_equivalent _ hb)=> x z.
  rewrite !real_total_integrand_graph.
  pose gr := @giusti_10_15_dirichlet_test_gradient_representative R m k U hU q.
  suff -> : (\sum_(ij : I) valF (F0 ij) x*valF (gr ij) x) =
      \sum_(ij : I) f x (e ij.1) ij.2*valF (gr ij) x.
    suff -> : (\sum_(j < k) valF (G j) x*tv (q j) x) = \sum_(j < k) g x j*tv (q j) x by [].
    by apply: eq_bigr=> j _; rewrite gE.
  by apply: eq_bigr=> ij _; rewrite fE.
split.
- pose Q := (@module_quotient R V (@giusti_ltwo_null_subspace R T mu hm)).
  pose Bq := (@giusti_ltwo_quotient_pairing R T mu hm).
  pose hq := (@giusti_ltwo_quotient_inner_product R T mu hm).
  pose hGrad := (@giusti_product_inner_product R Q I Bq hq).
  pose hValue := (@giusti_product_inner_product R Q [the finType of 'I_k] Bq hq).
  pose Pr := (@giusti_ltwo_field_projection R T I mu hm).
  pose Vr := (@giusti_ltwo_field_projection R T [the finType of 'I_k] mu hm).
  pose Nu := inner_norm hGrad (Pr P).
  pose Nf := inner_norm hGrad (Pr F0).
  pose Ng := inner_norm hValue (Vr G).
  exists (Nu^+2),(Nf^+2),(Ng^+2); split.
  - have h := @giusti_ltwo_field_norm_integral R T I mu hm P.
    apply: (measure_integral_graph_equivalent _ h)=> x z.
    rewrite !real_total_integrand_graph elliptic_hom_norm_square pair_bigA.
    suff -> : (\sum_(ij : I) (Du x (e ij.1) ij.2)^+2) =
        \sum_(ij : I) (valF (P ij) x)^+2 by [].
    by apply: eq_bigr=> -[i j] _ /=; rewrite /Du giusti_10_61_assembled_gradientE.
  split.
  - have h := @giusti_ltwo_field_norm_integral R T I mu hm F0.
    apply: (measure_integral_graph_equivalent _ h)=> x z.
    rewrite !real_total_integrand_graph elliptic_hom_norm_square pair_bigA.
    suff -> : (\sum_(ij : I) (f x (e ij.1) ij.2)^+2) =
        \sum_(ij : I) (valF (F0 ij) x)^+2 by [].
    by apply: eq_bigr=> ij _; rewrite fE.
  split.
  - have h := @giusti_ltwo_field_norm_integral R T [the finType of 'I_k] mu hm G.
    apply: (measure_integral_graph_equivalent _ h)=> x z.
    rewrite !real_total_integrand_graph inner_norm_sqr /euclidean_inner_product.
    suff -> : (\sum_(j < k) g x j*g x j) = \sum_(j < k) (valF (G j) x)^+2 by [].
    by apply: eq_bigr=> j _; rewrite gE expr2.
  have hN0 : 0 <= Nu := inner_norm_nonnegative _ _.
  have hN1 : 0 <= Nf+rho*Ng := addr_ge0 (inner_norm_nonnegative _ _)
    (mulr_ge0 hR (inner_norm_nonnegative _ _)).
  have hB : Nu <= c^-1*(Nf+rho*Ng) by rewrite ler_pdivlMl //; exact: hBound.
  have hCi : 0 <= c^-1 by rewrite invr_ge0; exact: ltW hc.
  have h1 : Nu^+2 <= (c^-1*(Nf+rho*Ng))^+2 by rewrite (ler_sqr hN0 (mulr_ge0 hCi hN1)).
  rewrite exprMn in h1.
  apply: le_trans h1 _.
  have h := sqr_ge0 (Nf-rho*Ng).
  have h2 : (Nf+rho*Ng)^+2 <= 2*(Nf^+2+rho^+2*Ng^+2).
  - rewrite -subr_ge0.
    have e : 2*(Nf^+2+rho^+2*Ng^+2)-(Nf+rho*Ng)^+2=(Nf-rho*Ng)^+2 by ring.
    by rewrite e.
  have e : (2*(c^-1)^+2)*(Nf^+2+rho^+2*Ng^+2) =
      (c^-1)^+2*(2*(Nf^+2+rho^+2*Ng^+2)) by ring.
  rewrite e.
  exact: (@ler_wpM2l R ((c^-1)^+2) (sqr_ge0 _) _ _ h2).
have [hTheta [a [b [ha [hb [haL hbL]]]]]] :=
  @giusti_10_62_dirichlet_vector_approximation R m k U hU u Fc p hu
    (fun i => conj (hL0 i) (hDer (i.1,i.2)).2).
split; first exact: hTheta.
exists a,b; split.
- move=> l; split; last exact: ha l.
  apply: (@giusti_10_61_euclidean_value_measurable R T k mu hm _)=> j.
  have hTest := @gt_7_24_smooth_test_lp R m U hU (p l j) 2 (ler1n R 2).
  have hL := @total_scalar_lp_subtract R T mu hm (2:R)%:E _ _ hTest (hu j).1.
  have eV : (fun x => (theta l x-u x) j) = fun x => tv (p l j) x-u x j.
    by apply: funext=> x; rewrite /theta /giusti_10_61_assemble_vector_test !ffunE.
  by rewrite eV; exact: hL.2.1.
split; last by split.
move=> l; split; last exact: hb l.
apply: (@giusti_10_61_euclidean_gradient_measurable R T m k mu hm _)=> -[i j].
have hTest := @gt_7_24_smooth_test_lp R m U hU (derive (word i) (p l j)) 2 (ler1n R 2).
have hL := @total_scalar_lp_subtract R T mu hm (2:R)%:E _ _ hTest (hL0 (i,j)).
apply: (@measurable_function_almost_equal R T _ mu hm _ _ hL.2.1).
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _
  (@measure_restrict_almost_everywhere_set R T Leb (@euclidean_lebesgue_is_measure R m) U))=> x hx.
exists (tv (derive (word i) (p l j)) x-Fc x i j); split; first by [].
have eDx : (d0 (theta l) x-Du x) (e i) = d0 (theta l) x (e i)-Du x (e i).
  have h : (d0 (theta l) x-Du x) (e i)+Du x (e i) = d0 (theta l) x (e i).
    by rewrite -hom_addE subrK.
  by move: (congr1 (fun v : Y => v-Du x (e i)) h); rewrite addrK.
change ((d0 (theta l) x-Du x) (e i) j = tv (derive (word i) (p l j)) x-Fc x i j).
rewrite eDx !ffunE.
change (d0 (theta l) x (e i) j-Du x (e i) j = tv (derive (word i) (p l j)) x-Fc x i j).
by rewrite (@giusti_10_61_assembled_gradient_entry R m k U hU (p l) x i j hx)
  /Du giusti_10_61_assembled_gradientE.
Qed.
End DirichletPhysicalConstantSolution.
