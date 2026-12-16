(** MK2, Lemma 7.6. Apply Giusti's direct method to the actual
    autonomous integral on the affine Dirichlet class and use
    compactly supported gradient variations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP SymmetricMonomialTuples Distributions DistributionIteratedDerivative
  ModuleQuotient SubspaceCarrier TotalScalarLpUP TotalScalarLpFiniteSeminorm ExtendedRealOrderLimit
  EuclideanHomInnerCharts ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  NormHigherDifferentialUP NormClassOneUP BorelFunctionUP.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct HilbertGradientClosure DirichletTestGradientEmbedding DirichletWeakRealisation DirichletVolumeFunctional
  AutonomousGradientMinimum.
From MK2 Require Import DirichletGradientFields DirichletGradientFlux DirichletQuotientEnergy.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletAutonomousMinimum.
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
Variable g : {ffun I -> V}.
Variables mass rho : R.
Hypotheses (hMass : 0 <= mass) (hMassE : mu setT=mass%:E) (hR : 0 <= rho).
Hypothesis hP : forall phi, inner_norm hValue (Value (values phi)) <= rho * N (G phi).

Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation HT := (real_norm_metric_space GH).
Local Notation ST := (real_norm_metric_space GS).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o NH NS GH GS).
Local Notation evG := (fun j => @ContinuousMultilinear.evaluation R j H R^o NH NS GH GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o NH NS GH GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o NH NS GH GS).
Local Notation DN f j x z := (has_norm_higher_differential NH evG ZN setT f j x z).
Variables (F0 : H -> R^o) (D : forall j, H -> Z j).
Local Notation DG z := (continuous_multilinear_one_operator (hZ 1%N) (D 1%N z)).
Variables (c C : R).
Hypotheses (hc : 0 < c) (hC : 0 <= C) (hG0 : 0 <= F0 0).
Hypotheses (hGc : norm_class_zero NH NS setT F0)
  (hBounds : forall v, c*(NH v)^+2/2 <= F0 v-F0 0 <= C*(NH v)^+2/2)
  (hDiff : forall j x, DN F0 j x (D j x))
  (hDc : norm_class_zero NH (ZN 2%N) setT (D 2%N))
  (hDiag : forall x u, c*(NH u)^+2 <= evG 2%N [ffun _ : 'I_2 => u] (D 2%N x)
    <= C*(NH u)^+2)
  (hGrowth : forall z w, `|DG z w| <= C*NH z*NH w)
  (hBorel : forall w, is_borel_function (fun z : HT => (DG z w : ST))).
Local Notation Grad := (@mk2_7_6_gradient_field R m k T mu hm).
Local Notation Energy := (@mk2_7_6_quotient_energy R m k T mu hm F0).
Local Notation reprF := (@mk2_7_6_quotient_representative R m k T mu hm).

Theorem mk2_7_6_dirichlet_integral_minimizer :
  exists (u : X -> Y) (Du : {ffun I -> V}) (phi : nat -> Tests),
    (forall j : 'I_k, L (fun x => u x j) /\ Lim (fun l => norm (fun x => tv (phi l j) x-u x j))) /\
    (forall ij : I, has_weak_derivative hU (gt_one_coordinate_multiindex ij.1)
      (fun x => u x ij.2) (valF (Du ij)) /\
      Lim (fun l => norm (fun x => tv (derive (word ij.1) (phi l ij.2)) x-valF (Du ij) x))) /\
    (forall v, W v -> Energy (Project g+Project Du) <= Energy (Project g+v)) /\
    forall theta : Tests, It (fun x => DG (Grad (g+Du) x) (Grad (lift theta) x)) 0.
Proof.
have hLow : exists b, forall v, W v -> b <= Energy (Project g+v).
  exists (F0 0*mass)=> v _.
  have h := @mk2_7_6_quotient_energy_bounds R m k T mu hm F0 c C mass hc hG0 hMassE hGc hBounds (Project g+v).
  have hPos : 0 <= c*(N (Project g+v))^+2/2 := divr_ge0
    (mulr_ge0 (ltW hc) (sqr_ge0 _)) (ler0n R 2).
  exact: le_trans (ler_wpDr hPos (lexx _)) (andP h).1.
have hCoercive a : exists M, 0 <= M /\ forall v, W v -> Energy (Project g+v) <= a -> N v <= M.
  have [M [hM h]] := @mk2_7_6_quotient_energy_coercive R m k T mu hm F0 c C mass hc hG0
    hMass hMassE hGc hBounds (Project g) a.
  by exists M; split=> // v _; exact: h.
have hSupport (u : Fields) : exists l : Fields, forall v, Energy u + B l (v-u) <= Energy v.
  have [l hL] := @mk2_7_6_gradient_flux R m k T mu hm (fun z => DG z) C hC hGrowth hBorel (reprF u).
  exists l=> v.
  pose a := reprF (v-u).
  have h := @mk2_7_6_quotient_energy_increment R m k T mu hm F0 D c C mass hc hG0 hMassE
    hGc hBounds hDiff hDc hDiag 1 (reprF u) a _ (hL a).
  rewrite /a !mk2_7_6_quotient_representativeE
    scale1r expr1n ?mulr1 ?mul1r [u+(v-u)]addrC subrK in h.
  have h0 : 0 <= c*(N (v-u))^+2/2 := divr_ge0 (mulr_ge0 (ltW hc) (sqr_ge0 _)) (ler0n R 2).
  have hle : 0 <= Energy v-Energy u-B l (v-u) := le_trans h0 (andP h).1.
  have h' := lerD (lexx (Energy u+B l (v-u))) hle.
  have he : Energy u+B l (v-u)+(Energy v-Energy u-B l (v-u)) = Energy v by ring.
  by rewrite addr0 he in h'.
have [u [Du [phi [hu [hDu [hW hMin]]]]]] :=
  @giusti_4_6_minimizing_sobolev_gradient R m k U hU g Energy mass rho hMass hMassE hR hP
    hLow hCoercive hSupport.
exists u,Du,phi; split; first exact hu.
split; first exact hDu.
split; first exact hMin.
move=> theta.
pose w := g+Du.
have eW : Project w=Project g+Project Du.
  have h := @mk2_7_6_gradient_field_projection_linear R m k T mu hm 1 g Du.
  by rewrite !scale1r in h.
have hTest : W (Project (lift theta)).
  change (W ((hom_as_linear G) theta)).
  exact: giusti_gradient_closure_test.
have [l hL] := @mk2_7_6_gradient_flux R m k T mu hm (fun z => DG z) C hC hGrowth hBorel w.
have hPair := hL (lift theta).
have hz : B l (Project (lift theta))=0.
  apply: (@mk2_7_6_quotient_energy_stationary R m k T mu hm F0 D c C mass hc hG0 hMassE
    hGc hBounds hDiff hDc hDiag w (lift theta) _ hC hPair).
  move=> t; rewrite eW -addrA.
  exact: hMin _ (subspace_add hW (subspace_scale t hTest)).
by rewrite hz in hPair.
Qed.
End DirichletAutonomousMinimum.
