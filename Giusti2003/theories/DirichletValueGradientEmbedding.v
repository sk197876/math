(** Giusti (2003), Theorem 10.5, p. 354. Place the values
    and gradients of a smooth compact test in one quadratic
    space so that the weak limit retains both coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness InnerProductUP RealNormUP NormMetric
  NormDifferentialUP EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP Distributions SmoothTestEvaluation ModuleQuotient SubspaceCarrier.
From GT2001 Require Import SobolevCompactTestLp.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient
  SquareIntegrableFields FiniteHilbertProduct.
From Giusti2003 Require Import DirichletTestGradientEmbedding.
From Giusti2003 Require Import DirichletVolumeFunctional.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletValueGradientEmbedding.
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
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation Tests := (GRing.Lmodule.clone R {ffun 'I_k -> DT} _).
Local Notation F := (GRing.Lmodule.clone R (T -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R T mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation Q := (@module_quotient R V (@giusti_ltwo_null_subspace R T mu hm)).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R T mu hm).
Local Notation hq := (@giusti_ltwo_quotient_inner_product R T mu hm).
Local Notation G := (@giusti_10_15_dirichlet_gradient_embedding R m k U hU).

Local Notation J := [the finType of ('I_k + ('I_m * 'I_k))%type].
Local Notation Fields := (GRing.Lmodule.clone R {ffun J -> Q} _).
Local Notation tV := (@giusti_10_61_test_values R m k U hU).
Local Notation tG := (@giusti_10_15_dirichlet_test_gradient_representative R m k U hU).
Local Notation pJ := (@giusti_ltwo_field_projection R T J mu hm).
Local Notation pV := (@giusti_ltwo_field_projection R T [the finType of 'I_k] mu hm).
Local Notation pG := (@giusti_ltwo_field_projection R T I mu hm).

Definition giusti_10_5_value_gradient_coordinates (u : {ffun 'I_k -> V}) (F0 : {ffun I -> V}) : {ffun J -> V} :=
  [ffun q => match q with inl j => u j | inr i => F0 i end].
Local Notation combine := giusti_10_5_value_gradient_coordinates.
Local Notation pack phi := (pJ (combine (tV phi) (tG phi))).

Local Lemma pack_value phi j : pack phi (inl j) = pV (tV phi) j.
Proof. by rewrite /giusti_ltwo_field_projection /giusti_10_5_value_gradient_coordinates !ffunE. Qed.

Local Lemma pack_gradient phi i : pack phi (inr i) = G phi i.
Proof.
by rewrite /giusti_10_15_dirichlet_gradient_embedding /giusti_ltwo_field_projection
  /giusti_10_5_value_gradient_coordinates !ffunE.
Qed.

Local Lemma giusti_10_5_value_gradient_embedding_linear : linear (fun phi : Tests => (pack phi : Fields)).
Proof.
move=> a phi psi.
apply/ffunP=> q.
change (pack (a*:phi+psi) q = ((a*:pack phi+pack psi : Fields) q)).
have eR : ((a*:pack phi+pack psi : Fields) q) = a*:pack phi q+pack psi q.
  by rewrite !ffunE.
rewrite {}eR; case: q=> [j|i].
- rewrite !pack_value.
  have h := @giusti_10_61_test_value_projection_linear R m k U hU a phi psi.
  by move: (congr1 (fun z : {ffun 'I_k -> Q} => z j) h); rewrite !ffunE.
rewrite !pack_gradient.
have h : G (a*:phi+psi) = a*:G phi+G psi := hom_linear G a phi psi.
by rewrite h !ffunE.
Qed.

Definition giusti_10_5_value_gradient_embedding : Hom Tests Fields :=
  @HomMap R Tests Fields _ (introT (asboolP _) giusti_10_5_value_gradient_embedding_linear).

Lemma giusti_10_5_value_gradient_embedding_value phi j :
  giusti_10_5_value_gradient_embedding phi (inl j) = pV (tV phi) j.
Proof. exact: pack_value. Qed.

Lemma giusti_10_5_value_gradient_embedding_gradient phi i :
  giusti_10_5_value_gradient_embedding phi (inr i) = G phi i.
Proof. exact: pack_gradient. Qed.
End DirichletValueGradientEmbedding.
