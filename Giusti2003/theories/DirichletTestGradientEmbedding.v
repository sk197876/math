(** Giusti (2003), Theorem 10.15 and (10.61), pp. 368–370.
    Map a smooth vector test to its actual coordinate gradient in the
    finite Hilbert product of the scalar quadratic spaces. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP SymmetricMonomialTuples Distributions DistributionIteratedDerivative
  SmoothTestEvaluation ModuleQuotient SubspaceCarrier TotalScalarLpUP.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevCompactTestLp.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient
  SquareIntegrableFields FiniteHilbertProduct.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletTestGradientEmbedding.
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
Local Notation Q := (@module_quotient R V (@giusti_ltwo_null_subspace R T mu hm)).
Local Notation Fields := (GRing.Lmodule.clone R {ffun I -> Q} _).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R T mu hm).
Local Notation hq := (@giusti_ltwo_quotient_inner_product R T mu hm).
Local Notation B := (@giusti_product_pairing R Q I Bq).
Local Notation hB := (@giusti_product_inner_product R Q I Bq hq).
Local Notation E := (@giusti_ltwo_field_projection R T I mu hm).
Local Notation grad phi ij := (tv (derive (word ij.1) (phi ij.2))).

Local Lemma giusti_10_15_dirichlet_test_gradient_lp (phi : Tests) (ij : I) :
  S (grad phi ij).
Proof.
have h : (1:R) <= 2 by rewrite ler1n.
exact: (@gt_7_24_smooth_test_lp R m U hU (derive (word ij.1) (phi ij.2)) 2 h).
Qed.

Definition giusti_10_15_dirichlet_test_gradient_representative (phi : Tests) : {ffun I -> V} :=
  [ffun ij => @subspace_lift R F S (grad phi ij) (giusti_10_15_dirichlet_test_gradient_lp phi ij)].
Local Notation lift := giusti_10_15_dirichlet_test_gradient_representative.

Lemma giusti_10_15_dirichlet_test_gradient_representativeE (phi : Tests) (ij : I) :
  valF (lift phi ij) = grad phi ij.
Proof. by rewrite /lift ffunE subspace_liftE. Qed.

Local Lemma giusti_10_15_dirichlet_gradient_embedding_linear : linear (fun phi : Tests => (E (lift phi) : Fields)).
Proof.
move=> a phi psi.
have hLift : lift (a*:phi+psi) = a*:lift phi+lift psi.
  apply/ffunP=> ij; apply: val_inj.
  change (valF (lift (a*:phi+psi) ij) = valF ((a*:lift phi+lift psi) ij)).
  have e : (a*:lift phi+lift psi) ij = a*:lift phi ij+lift psi ij by rewrite !ffunE.
  rewrite e (@giusti_10_15_dirichlet_test_gradient_representativeE (a*:phi+psi) ij).
  rewrite (linearP valF).
  change (grad (a*:phi+psi) ij = a*:valF (lift phi ij)+valF (lift psi ij)).
  rewrite (@giusti_10_15_dirichlet_test_gradient_representativeE phi ij)
    (@giusti_10_15_dirichlet_test_gradient_representativeE psi ij).
  have ep : (a*:phi+psi) ij.2 = a*:phi ij.2+psi ij.2 by rewrite !ffunE.
  rewrite ep (hom_linear (derive (word ij.1))).
  exact (@smooth_test_values_linear R X R^o NX NS GX GS U DS ev hS
    a (derive (word ij.1) (phi ij.2)) (derive (word ij.1) (psi ij.2))).
rewrite hLift.
apply/ffunP=> ij.
by rewrite /giusti_ltwo_field_projection !ffunE linearP.
Qed.

Definition giusti_10_15_dirichlet_gradient_embedding : Hom Tests Fields :=
  @HomMap R Tests Fields _ (introT (asboolP _) giusti_10_15_dirichlet_gradient_embedding_linear).
Local Notation D := giusti_10_15_dirichlet_gradient_embedding.
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_10_15_dirichlet_test_gradient_pairing (phi psi : Tests) :
  It (fun x => \sum_(ij : I) grad phi ij x * grad psi ij x) (B (D phi) (D psi)).
Proof.
have h := @giusti_ltwo_field_pairing_integral R T I mu hm (lift phi) (lift psi).
have e : (fun x => \sum_(ij : I) valF (lift phi ij) x * valF (lift psi ij) x) =
    fun x => \sum_(ij : I) grad phi ij x * grad psi ij x.
  by apply: funext=> x; apply: eq_bigr=> ij _; rewrite !giusti_10_15_dirichlet_test_gradient_representativeE.
by rewrite e in h.
Qed.

Theorem giusti_10_15_dirichlet_test_gradient_square (phi : Tests) :
  It (fun x => \sum_(ij : I) (grad phi ij x)^+2) ((inner_norm hB (D phi))^+2).
Proof.
have h := @giusti_ltwo_field_norm_integral R T I mu hm (lift phi).
have e : (fun x => \sum_(ij : I) (valF (lift phi ij) x)^+2) =
    fun x => \sum_(ij : I) (grad phi ij x)^+2.
  by apply: funext=> x; apply: eq_bigr=> ij _; rewrite giusti_10_15_dirichlet_test_gradient_representativeE.
by rewrite e in h.
Qed.
End DirichletTestGradientEmbedding.
