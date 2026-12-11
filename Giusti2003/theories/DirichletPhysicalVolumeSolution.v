(** Giusti (2003), section 10.4, pp. 369–370, equations (10.61)
    and (10.62). Assemble the zero-trace Laplace solution and its
    first-gradient bound in the form needed by Theorem 10.3. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP SymmetricMonomialTuples Distributions DistributionIteratedDerivative
  ModuleQuotient SubspaceCarrier TotalScalarLpUP TotalScalarLpLattice TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  ExtendedRealOrderLimit EuclideanBallVolume RealPower TopologicalBorel
  EuclideanHomInnerCharts Hom CurrentMapDifferential EllipticSystemForms ClassOneWeakHarmonic
  PartialFunctionBasic MeasurableFunctionUP MeasurableAlmostModification
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality AdmissibleDeformationRectifiableRestriction.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevCompactTestLp
  SobolevLocalIntegrability SobolevLpWeakClosure WeakDerivative.
From GT2001 Require Import SobolevCompactTestDerivative.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct HilbertGradientClosure.
From Giusti2003 Require Import DirichletTestGradientEmbedding DirichletVolumeFunctional DirichletGradientApproximationSequence DirichletGradientRepresentatives.
From Giusti2003 Require Import DirichletVolumeGradientSolution DirichletValueLimit.
From Giusti2003 Require Import DirichletTestPoincare SquareIntegrableFields.
From Giusti2003 Require Import DirichletVolumeSolution.
From Giusti2003 Require Import DirichletVolumeVectorEquation
  DirichletVectorApproximation DirichletVectorTestAssembly DirichletGradientAssembly DirichletPhysicalEnergy
  DirichletEuclideanMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletPhysicalVolumeSolution.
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
Variable g : X -> Y.
Hypothesis hG : forall j : 'I_k, L (fun x => g x j).
Variable mass : R.
Hypotheses (hDim : (0 < m)%N) (hMass : 0 < mass) (hVol : Leb U = mass%:E)
  (hUmeas : borel_set (U : set T)).
Local Notation rho := (real_power (mass/(@euclidean_unit_ball_volume R m)) (m%:R)^-1).

Theorem giusti_10_61_physical_dirichlet_solution_with_poincare :
  exists (u : X -> Y) (Du : X -> H) (theta : nat -> X -> Y),
    MF YT u /\ MF HT Du /\ (exists c : R, It (fun x => (NY (u x))^+2) c) /\
    (forall ij : I, has_weak_derivative hU (gt_one_coordinate_multiindex ij.1)
      (fun x => u x ij.2) (fun x => Du x (e ij.1) ij.2)) /\
    (forall h, is_elliptic_system_test U h -> exists a : R,
      It (fun x => dotH (Du x) (d h x)) a /\ It (fun x => dotY (g x) (h x)) a) /\
    (exists a b : R, It (fun x => (NH (Du x))^+2) a /\
      It (fun x => (NY (g x))^+2) b /\ a <= rho^+2*b /\
      exists c, It (fun x => (NY (u x))^+2) c /\ c <= rho^+2*a) /\
    (forall l, is_elliptic_system_test U (theta l)) /\
    (exists a b : nat -> R,
      (forall l, MF YT (fun x => theta l x-u x) /\ It (fun x => (NY (theta l x-u x))^+2) (a l)) /\
      (forall l, MF HT (fun x => d0 (theta l) x-Du x) /\ It (fun x => (NH (d0 (theta l) x-Du x))^+2) (b l)) /\ Lim a /\ Lim b).
Proof.
pose G : {ffun 'I_k -> V} := [ffun j => @subspace_lift R F S (fun x => g x j) (hG j)].
have gE x j : valF (G j) x = g x j by rewrite /G ffunE subspace_liftE.
have eG : (fun x => ([ffun j => valF (G j) x] : Y)) = g.
  by apply: funext=> x; apply/ffunP=> j; rewrite ffunE gE.
have hR : 0 <= rho := real_power_nonnegative _ _.
have hMassE : mu setT=mass%:E by rewrite /measure_restrict setIT hVol.
have hs := @giusti_10_61_laplace_zero_trace_weak_solution_with_poincare R m k U hU G mass rho
  (ltW hMass) hMassE hR (@giusti_10_62_poincare_on_actual_tests R m k U hU hUmeas mass hDim hMass hVol).
destruct hs as [u [F0 [p [hu [hDer [hBound [hPoincare hWeak]]]]]]].
pose Fc x i j := valF (F0 (i,j)) x.
pose Du x := @giusti_10_61_assemble_gradient R m k (Fc x).
pose theta l := @giusti_10_61_assemble_vector_test R m k U hU (p l).
have hF (i : I) : L (fun x => Fc x i.1 i.2) := @subspace_valP R F S (F0 (i.1,i.2)).
have eD i j : (fun x => Du x (e i) j) = fun x => Fc x i j.
  by apply: funext=> x; rewrite /Du giusti_10_61_assembled_gradientE.
pose U0 : {ffun 'I_k -> V} := [ffun j => @subspace_lift R F S (fun x => u x j) (hu j).1].
have hU0 j x : valF (U0 j) x = u x j by rewrite /U0 ffunE subspace_liftE.
pose Z := (@giusti_ltwo_null_subspace R T mu hm).
pose Q := (@module_quotient R V Z).
pose Bq := (@giusti_ltwo_quotient_pairing R T mu hm).
pose hq := (@giusti_ltwo_quotient_inner_product R T mu hm).
pose hValue := (@giusti_product_inner_product R Q [the finType of 'I_k] Bq hq).
pose hGrad := (@giusti_product_inner_product R Q I Bq hq).
pose value := (@giusti_ltwo_field_projection R T [the finType of 'I_k] mu hm U0).
pose grad := (@giusti_ltwo_field_projection R T I mu hm F0).
pose c := (inner_norm hValue value)^+2.
have hCV : It (fun x => (NY (u x))^+2) c.
  have h := @giusti_ltwo_field_norm_integral R T [the finType of 'I_k] mu hm U0.
  have eU : (fun x : X => (NY (u x))^+2) = fun x => \sum_(j < k) (valF (U0 j) x)^+2.
    apply: funext=> x; rewrite inner_norm_sqr /euclidean_inner_product.
    by apply: eq_bigr=> j _; rewrite hU0 expr2.
  by rewrite eU; exact: h.
exists u,Du,theta; split.
- apply: (@giusti_10_61_euclidean_value_measurable R T k mu hm u)=> j.
  exact: (hu j).1.2.1.
split.
- apply: (@giusti_10_61_euclidean_gradient_measurable R T m k mu hm Du)=> i.
  by rewrite eD; exact: (hF i).2.1.
split.
- by exists c.
split.
- move=> [i j] /=.
  by rewrite eD; exact: (hDer (i,j)).1.
split.
- apply: (@giusti_10_61_vector_dirichlet_equation R m k U hU g Fc)=> q.
  have [a [ha hb]] := hWeak q.
  have e : (fun x => \sum_(j < k) valF (G j) x*tv (q j) x) =
      fun x => \sum_(j < k) g x j*tv (q j) x.
    by apply: funext=> x; apply: eq_bigr=> j _; rewrite gE.
  have eGrad : (fun x => \sum_(ij : I) Fc x ij.1 ij.2*tv (derive (word ij.1) (q ij.2)) x) =
      fun x => \sum_(ij : I) valF (F0 ij) x*tv (derive (word ij.1) (q ij.2)) x.
    by apply: funext=> x; apply: eq_bigr=> -[i j].
  exists a; split; first by rewrite eGrad.
  by rewrite -e.
split.
- have [a [b [ha [hb hB]]]] := @giusti_10_62_dirichlet_physical_energy R T m k mu hm G F0 rho hR hBound.
  have eSq : (fun x : X => (NY [ffun j => valF (G j) x])^+2) = fun x => (NY (g x))^+2.
    by apply: funext=> x; congr ((NY _)^+2); apply/ffunP=> j; rewrite ffunE gE.
  rewrite eSq in hb.
  exists a,b; split=> //; split=> //; split=> //; exists c; split=> //.
  have hG0 := @giusti_ltwo_field_norm_integral R T I mu hm F0.
  have eF : (fun x : X => (NH (Du x))^+2) = fun x => \sum_(ij : I) (valF (F0 ij) x)^+2.
    apply: funext=> x; rewrite elliptic_hom_norm_square pair_bigA.
    by apply: eq_bigr=> -[i j] _; rewrite /Du giusti_10_61_assembled_gradientE.
  have hGI : It (fun x => (NH (Du x))^+2) ((inner_norm hGrad grad)^+2).
    by rewrite eF; exact: hG0.
  have ea := EFin_inj (measure_integral_unique ha hGI).
  rewrite ea /c -exprMn.
  rewrite (ler_sqr (inner_norm_nonnegative hValue value)
    (mulr_ge0 hR (inner_norm_nonnegative hGrad grad))).
  exact: hPoincare U0 hU0.
have [hTheta [a [b [ha [hb [haL hbL]]]]]] :=
  @giusti_10_62_dirichlet_vector_approximation R m k U hU u Fc p hu
    (fun i => conj (hF i) (hDer (i.1,i.2)).2).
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
have hL := @total_scalar_lp_subtract R T mu hm (2:R)%:E _ _ hTest (hF (i,j)).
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
Theorem giusti_10_61_physical_dirichlet_solution :
  exists (u : X -> Y) (Du : X -> H) (theta : nat -> X -> Y),
    MF YT u /\ MF HT Du /\ (exists c : R, It (fun x => (NY (u x))^+2) c) /\
    (forall ij : I, has_weak_derivative hU (gt_one_coordinate_multiindex ij.1)
      (fun x => u x ij.2) (fun x => Du x (e ij.1) ij.2)) /\
    (forall h, is_elliptic_system_test U h -> exists a : R,
      It (fun x => dotH (Du x) (d h x)) a /\ It (fun x => dotY (g x) (h x)) a) /\
    (exists a b : R, It (fun x => (NH (Du x))^+2) a /\
      It (fun x => (NY (g x))^+2) b /\ a <= rho^+2*b) /\
    (forall l, is_elliptic_system_test U (theta l)) /\
    (exists a b : nat -> R,
      (forall l, MF YT (fun x => theta l x-u x) /\ It (fun x => (NY (theta l x-u x))^+2) (a l)) /\
      (forall l, MF HT (fun x => d0 (theta l) x-Du x) /\ It (fun x => (NH (d0 (theta l) x-Du x))^+2) (b l)) /\ Lim a /\ Lim b).
Proof.
have [u [Du [theta [hu [hDu [hU0 [hWeak [hEq [hB [hTh hApprox]]]]]]]]]] :=
  giusti_10_61_physical_dirichlet_solution_with_poincare.
exists u,Du,theta; split=> //; split=> //; split=> //; split=> //; split=> //; split; last by split.
by have [a [b [ha [hb [hBound _]]]]] := hB; exists a,b; split=> //; split.
Qed.
End DirichletPhysicalVolumeSolution.
