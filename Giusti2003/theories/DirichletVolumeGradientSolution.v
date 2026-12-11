(** Giusti (2003), §10.4, pp. 369–370, equations (10.61) and (10.62).
    Construct the variational gradient of the zero-trace Laplace
    solution in the closure of the actual smooth gradients. *)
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
From Giusti2003 Require Import DirichletTestGradientEmbedding DirichletVolumeFunctional GradientClosureInnerProductSolution.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVolumeGradientSolution.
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
Variable g : {ffun 'I_k -> V}.
Local Notation load := (@giusti_10_61_volume_load R m k U hU g).

Theorem giusti_10_61_volume_gradient_solution (rho : R) :
  0 <= rho ->
  (forall phi, inner_norm hValue (Value (values phi)) <= rho * inner_norm hGrad (G phi)) ->
  exists Du : {ffun I -> V}, closure (Project Du) /\
    inner_norm hGrad (Project Du) <= rho*inner_norm hValue (Value g) /\
    forall (phi : Tests), exists a : R,
      It (fun x => \sum_(ij : I) valF (Du ij) x * tv (derive (word ij.1) (phi ij.2)) x) a /\
      It (fun x => \sum_(j < k) valF (g j) x * tv (phi j) x) a.
Proof.
move=> hR hP.
have hHilbert := @giusti_ltwo_field_hilbert R T I mu hm.
have hC : 0 <= rho*inner_norm hValue (Value g) := mulr_ge0 hR (inner_norm_nonnegative _ _).
have hL (phi : Tests) : `|load phi| <= (rho*inner_norm hValue (Value g))*inner_norm hGrad (gradient_linear phi).
  change (is_true (`|load phi| <= (rho*inner_norm hValue (Value g))*inner_norm hGrad (G phi))).
  exact (@giusti_10_61_volume_load_gradient_bound R m k U hU g rho hP phi).
pose hSol := @giusti_10_61_gradient_inner_product_solution R Fields Tests B hGrad
  gradient_linear load (rho*inner_norm hValue (Value g)) hHilbert hC hL.
destruct hSol as [w [hW hN]].
pose Du : {ffun I -> V} := [ffun ij => repr (inc w ij)].
have eDu : Project Du = inc w.
  apply/ffunP=> ij.
  rewrite /giusti_ltwo_field_projection /Du !ffunE.
  exact: (@quotient_projection_surjective R V Z (inc w ij)).
exists Du; split.
- by rewrite eDu; exact: subspace_valP w.
split.
- by rewrite eDu.
move=> phi.
exists (load phi); split; last exact: (@giusti_10_61_volume_load_integral R m k U hU g phi).
have h := @giusti_ltwo_field_pairing_integral R T I mu hm Du (lift phi).
have eDot : B (Project Du) (Project (lift phi)) = load phi.
  rewrite eDu.
  change (B (inc w) (G phi) = load phi).
  exact: hW phi.
have eI : (fun x => \sum_(ij : I) valF (Du ij) x*valF (lift phi ij) x) =
    fun x => \sum_(ij : I) valF (Du ij) x*tv (derive (word ij.1) (phi ij.2)) x.
  by apply: funext=> x; apply: eq_bigr=> ij _; rewrite giusti_10_15_dirichlet_test_gradient_representativeE.
by rewrite eDot eI in h.
Qed.
End DirichletVolumeGradientSolution.
