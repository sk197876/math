(** Giusti (2003), section 10.2, equation (10.32).
    Restrict the coercivity inequality for the compact
    smooth tests to the original Dirichlet domain and
    identify it with the coefficient form on the embedded
    test gradients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import EuclideanCoordinateTopology GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness HilbertSpaceUP InnerProductUP InnerRestrictedNorm
  InnerProductRestriction RealNormUP NormMetric NormDifferentialUP EuclideanLebesgueDimensions
  MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP SymmetricMonomialTuples
  Distributions DistributionIteratedDerivative ModuleQuotient SubspaceCarrier.
From GT2001 Require Import SobolevTraceGradientApproximation.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct HilbertGradientClosure GradientClosureSolution CoerciveWeakSolution.
From Giusti2003 Require Import DirichletTestGradientEmbedding DirichletVolumeFunctional GradientClosureInnerProductSolution.
From Federer Require Import Bilinear EuclideanHomInnerCharts CurrentMapDifferential EuclideanRankOneInner EllipticSystemForms EllipticTestExtension
  EllipticSymbolOperator EllipticIntegrationByParts SymmetricForms MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasureSubsetIntegral RealSubsetIntegralGraph RestrictedTotalLone TotalScalarCutoff
  ClassOneWeakHarmonic.
From Giusti2003 Require Import BoundaryVectorTestCoordinates DirichletGradientAssembly DirichletVectorTestAssembly.
From Giusti2003 Require Import DirichletCoordinateBilinearForm DirichletConstantFormIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletConstantTestCoercivity.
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
Local Notation Z := (@giusti_ltwo_null_subspace R T mu hm).
Local Notation Q := (@module_quotient R V Z).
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
Local Definition gradient_linear : {linear Tests -> Fields} := hom_as_linear G.
Local Notation closure := (@giusti_gradient_closure R Fields Tests B hGrad gradient_linear).
Local Notation W := (subspace_space closure).
Local Notation inc := (@subspace_val R Fields closure).
Local Notation Bc := (@restricted_inner_product R Fields B closure).
Local Notation hc := (@restricted_inner_productP R Fields B hGrad closure).
Local Notation testG := (@giusti_gradient_test_lift R Fields Tests B hGrad (hom_as_linear G)).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation e := (@coordinate_basis R m).
Local Notation diff f := (@current_map_differential R m k setT f).
Variable A : S_m H R^o 2.
Variable c : R.
Hypotheses (hUM : measure_measurable Leb (U : set T))
  (hStrong : @is_strong_ellipticity_bound R m k A c).
Local Notation coef ij kl := (elliptic_coefficient A ij.1 ij.2 kl.1 kl.2).
Local Notation form := (@giusti_10_32_coordinate_bilinear_form R Q I Bq (fun ij kl => coef ij kl)).

Theorem giusti_10_32_constant_test_coercivity (phi : Tests) :
  c*B (G phi) (G phi) <= form (G phi) (G phi).
Proof.
pose theta := @giusti_10_61_assemble_vector_test R m k U hU phi.
have hTheta := @giusti_10_61_assemble_vector_test_compact R m k U hU phi.
have hFull := @elliptic_test_whole_extension R m k U theta hTheta.
have [b [s [hb [hs hBS]]]] := hStrong.2 theta hFull.
have hOff x : ~U x -> diff theta x=0.
  exact: (@elliptic_test_restricted_gradient R m k U theta hTheta).2 x.
have hRestrict (f : T -> R) b0 :
    (forall x, ~U x -> f x=0) ->
    is_measure_subset_integral Leb setT (real_total_integrand f) b0%:E ->
    It f b0.
  move=> hz hf.
  have h := (@real_subset_integral_total R T Leb setT _ _ _ (fun _ _ => erefl)
    (fun _ h0 => False_rect _ (h0 Logic.I))).1 hf.
  apply: (@restricted_real_integral_cutoff_iff R T Leb (euclidean_lebesgue_is_measure R m) U f b0%:E hUM).2.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  rewrite !real_total_integrand_graph.
  case: (pselect (U x))=> hx; first by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off // hz.
have hb0 : It (fun x => elliptic_form_value A (diff theta x) (diff theta x)) b.
  apply: hRestrict hb=> x hx.
  by rewrite hOff // (bil0l (elliptic_form_symmetric_bilinear A).1).
have hs0 : It (fun x => (NH (diff theta x))^+2) s.
  apply: hRestrict hs=> x hx; by rewrite hOff // inner_norm0 expr0n.
have eG : G phi=Project (lift phi) by [].
have hCoord := (@giusti_10_5_assembled_test_coordinates R m k U hU phi).2.
have hb1 : It (fun x => elliptic_form_value A (diff theta x) (diff theta x)) (form (G phi) (G phi)).
  rewrite eG.
  have h := @giusti_10_32_constant_form_integral R m k A T mu hm (lift phi) (lift phi).
  have eD x : @giusti_10_61_assemble_gradient R m k (fun i j => valF (lift phi (i,j)) x) = diff theta x.
    apply: hom_ext=> y.
    rewrite -[y]euclidean_coordinate_expansion !linear_sum.
    apply: eq_bigr=> i _; rewrite !linearZ; congr (_ *: _).
    by apply/ffunP=> j; rewrite giusti_10_61_assembled_gradientE hCoord.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite !real_total_integrand_graph eD.
have hs1 : It (fun x => (NH (diff theta x))^+2) (B (G phi) (G phi)).
  have h := @giusti_ltwo_field_norm_integral R T I mu hm (lift phi).
  rewrite inner_norm_sqr -eG in h.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  rewrite !real_total_integrand_graph elliptic_hom_norm_square pair_bigA.
  suff -> : (\sum_(ij : I) (valF (lift phi ij) x)^+2) =
      (\sum_(ij : I) (diff theta x (e ij.1) ij.2)^+2) by [].
  by apply: eq_bigr=> -[i j] _ /=; rewrite hCoord.
have eb := EFin_inj (measure_integral_unique hb1 hb0).
have es := EFin_inj (measure_integral_unique hs1 hs0).
by rewrite eb es.
Qed.
End DirichletConstantTestCoercivity.
