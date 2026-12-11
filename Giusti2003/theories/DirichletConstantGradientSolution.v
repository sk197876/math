(** Giusti (2003), Proposition 10.2 and equation (10.32).
    Solve the constant-coefficient problem on the Hilbert closure
    and turn the resulting gradient classes into actual fields. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness HilbertSpaceUP InnerProductUP InnerRestrictedNorm
  InnerProductRestriction RealNormUP NormMetric NormDifferentialUP EuclideanLebesgueDimensions
  MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP SymmetricMonomialTuples
  Distributions DistributionIteratedDerivative ModuleQuotient SubspaceCarrier.
From GT2001 Require Import SobolevTraceGradientApproximation.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct HilbertGradientClosure GradientClosureSolution CoerciveWeakSolution.
From Giusti2003 Require Import DirichletTestGradientEmbedding DirichletVolumeFunctional DirichletGradientAssembly.
From Federer Require Import EllipticSystemForms EllipticSymbolOperator SymmetricForms CurrentMapDifferential.
From Giusti2003 Require Import DirichletGradientCoercivity DirichletConstantTestCoercivity
  DirichletCoordinateBilinearForm DirichletConstantFormIntegral DirichletDivergenceVolumeLoad.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletConstantGradientSolution.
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
Local Notation diff f := (@current_map_differential R m k setT f).
Local Notation N := (inner_norm hGrad).
Local Notation Ny := (inner_norm hValue).
Local Notation build f x := (@giusti_10_61_assemble_gradient R m k (fun i j => valF (f (i,j)) x)).
Variables (A : S_m H R^o 2) (c : R).
Hypotheses (hc0 : 0 < c) (hUM : measure_measurable Leb (U : set T))
  (hStrong : @is_strong_ellipticity_bound R m k A c).
Variables (f : {ffun I -> V}) (g : {ffun 'I_k -> V}) (rho : R).
Hypotheses (hR : 0 <= rho)
  (hP : forall phi, Ny (Value (values phi)) <= rho * N (G phi)).
Local Notation L := (@giusti_10_32_divergence_volume_load R m k U hU f g).
Local Notation coef ij kl := (elliptic_coefficient A ij.1 ij.2 kl.1 kl.2).
Local Notation form := (@giusti_10_32_coordinate_bilinear_form R Q I Bq (fun ij kl => coef ij kl)).
Local Notation a := (elliptic_form_value A).

Theorem giusti_10_32_constant_gradient_solution :
  exists Du : {ffun I -> V}, closure (Project Du) /\
    c*N (Project Du) <= N (Project f)+rho*Ny (Value g) /\
    forall (phi : Tests), exists b : R,
      It (fun x => a (build Du x) (build (lift phi) x)) b /\
      It (fun x => (\sum_(ij : I) valF (f ij) x*valF (lift phi ij) x) +
        (\sum_(j < k) valF (g j) x*tv (phi j) x)) b.
Proof.
have hHilbert := @giusti_ltwo_field_hilbert R T I mu hm.
have hSym := @giusti_10_32_coordinate_form_symmetric R Q I Bq hq (fun ij kl => coef ij kl)
  (@giusti_10_32_constant_coefficient_symmetric R m k A).
pose M := @giusti_10_32_coordinate_form_bound R I (fun ij kl => coef ij kl).
have [hM hUp] := @giusti_10_32_coordinate_form_boundE R Q I Bq hq (fun ij kl => coef ij kl).
have hTest := @giusti_10_32_constant_test_coercivity R m k U hU A c hUM hStrong.
pose C := N (Project f)+rho*Ny (Value g).
have hC : 0 <= C := addr_ge0 (inner_norm_nonnegative _ _) (mulr_ge0 hR (inner_norm_nonnegative _ _)).
have hL := @giusti_10_32_divergence_volume_load_bound R m k U hU f g rho hR hP.
have [w [hW hN]] := @giusti_10_32_solution_on_closed_gradients R Fields Tests B hGrad
  gradient_linear form c hSym hc0 L M C hHilbert hM hUp hTest hC hL.
pose Du : {ffun I -> V} := [ffun ij => repr (inc w ij)].
have eDu : Project Du = inc w.
  apply/ffunP=> ij.
  rewrite /giusti_ltwo_field_projection /Du !ffunE.
  exact: (@quotient_projection_surjective R V Z (inc w ij)).
exists Du; split.
- by rewrite eDu; exact: subspace_valP w.
split.
- by rewrite eDu.
move=> phi; exists (L phi); split.
- have h := @giusti_10_32_constant_form_integral R m k A T mu hm Du (lift phi).
  rewrite eDu in h.
  change (It (fun x => a (build Du x) (build (lift phi) x)) (form (inc w) (G phi))) in h.
  by rewrite (hW phi) in h.
exact: (@giusti_10_32_divergence_volume_load_integral R m k U hU f g phi).
Qed.
End DirichletConstantGradientSolution.
