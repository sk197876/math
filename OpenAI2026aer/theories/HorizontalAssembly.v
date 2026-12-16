(** OpenAI (2026), Lemma 2.9. The horizontal frame
    of a regular parametrisation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals classical_sets lra ring.
From Federer Require Import TensorUP Hom AlgebraUP RealNormUP GrassmannAbbreviations
  FiniteCoordinates LinearBasis FiniteIndependence EuclideanLinearMaps
  OrthonormalFamilies OrthonormalisationUP OrthogonalMaps OrthogonalBasisCriteria
  EuclideanInnerProduct InnerProductUP InnerNorm InnerNormInequalities
  InnerNormDifferential HilbertFormCompactness AdjointLaws EuclideanAdjoint
  EuclideanHomOperator EuclideanHomInnerCharts EuclideanHomCompositionBound
  EuclideanEndomorphismAlgebra OsculatingOrthogonalFrame NormDifferentialUP
  NormRegularity NormRegularityOperations NormRegularityLinearMaps PositiveGramSchmidtUP
  PositiveGramSchmidtSealed PositiveGramSchmidtOrthonormal PositiveGramSchmidtSmooth
  EuclideanFrameAssemblySmooth OrthonormalProjection FinitePrefixes InnerNormalization
  Bilinear InnerProductLaws FiniteSpans NormOperatorNormUP ContinuousOperatorUP.

From Allard Require Import AllardOrthogonalProjectors AllardHomInnerProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HorizontalAssembly.
Variables (R : realType) (m n : nat).
Local Notation V := (R_n R n).
Local Notation T := (R_n R m).
Local Notation A := (@euclidean_inner_product R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation J := (Hom T V).
Local Notation O := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R m n)).
Local Notation HN := (inner_norm (@euclidean_hom_inner_productP R m n)).
Local Notation GH := (inner_norm_real_norm (@euclidean_hom_inner_productP R m n)).
Local Notation e := (@coordinate_basis R m).
Local Notation basis := (@coordinate_basisP R m).
Local Notation orth := (@coordinate_basis_orthonormal R m).
Local Notation cols := (fun (M : J) i => M (e i)).
Local Notation gs := (is_positive_gram_schmidt hB).

(** Source for [aer_horizontal_columns]: blueprint
    lt:gaussian and Federer (1969), 1.7.1, p. 28.
    The columns span the image of the linear map. *)
Lemma aer_horizontal_columns (M : J) (y : V) :
  in_finite_span (cols M) y <-> exists v, M v = y.
Proof.
split.
- move=> [c ->]; exists (\sum_i c i *: e i).
  rewrite -(hom_as_linearE M) linear_sum.
  by apply: eq_bigr=> i _; rewrite linearZ hom_as_linearE.
move=> [v <-].
exists (fun i => A v (e i)).
rewrite -(hom_as_linearE M) {1}(@orthonormal_expansion R T A hA m e basis orth v)
  linear_sum.
by apply: eq_bigr=> i _; rewrite linearZ hom_as_linearE.
Qed.

(** Source for [aer_horizontal_assembly]: blueprint
    lt:gaussian and Federer (1969), 3.2.47, p. 282.
    Apply the positive Gram--Schmidt construction to
    the columns of the differential in their fixed order. *)
Theorem aer_horizontal_assembly (U : set T) (M : T -> J) :
  norm_class GT GO U M 1%N -> (forall x, U x -> injective (M x)) ->
  exists E : T -> J, norm_class GT GO U E 1%N /\
    forall x, U x ->
    [ /\ gs (cols (M x)) (cols (E x)),
      forall v w, B (E x v) (E x w) = A v w &
      forall y, (exists v, E x v = y) <-> (exists v, M x v = y) ].
Proof.
move=> reg inj.
have indep x (ux : U x) : finite_independent (cols (M x)).
  apply: (@finite_independent_map R (Finite.clone 'I_m _) T V (hom_as_linear (M x)) e).
  - by move=> v w; rewrite !hom_as_linearE; exact (inj x ux v w).
  exact (orthonormal_independent hA orth).
have each x : exists v : 'I_m -> V, U x -> gs (cols (M x)) v.
  case: (pselect (U x))=> ux.
  - exists (@PositiveGramSchmidt.family R V B hB m (cols (M x)) (indep x ux)).
    move=> _; exact: PositiveGramSchmidt.laws.
  exists (fun _=>0); by move=>/ux.
pose F x := projT1 (cid (each x)).
have rec0 x (ux : U x) : gs (cols (M x)) (F x) := projT2 (cid (each x)) ux.
have col i : norm_class GT GN U (fun x => M x (e i)) 1%N.
  pose P := @HomMap R J V (fun g => g (e i))
    (introT (asboolP _) (hom_eval_linear (e i))).
  have bd : norm_bounded_linear O N P.
    exists (NT (e i)); split; first exact (inner_norm_nonnegative hA _).
    by move=> g; rewrite mulrC; exact (norm_operator_bound (op g) _).
  exact (@norm_class_postcompose_linear R T J V NT O N GT GO GN U M P 1 bd reg).
have smooth i : norm_class GT GN U (fun x => F x i) 1%N.
  exact (@positive_gram_schmidt_norm_class R T V NT GT B hB m U
    (fun i x => M x (e i)) (fun i x => F x i) 1 rec0 col i).
pose E x := euclidean_frame_assembly e (F x).
have eqn x : cols (E x) = F x.
  by apply: funext=> i; exact (euclidean_frame_assemblyE (F x) orth i).
have field : norm_class GT GH U E 1%N.
  apply: (@euclidean_frame_assembly_norm_class R T NT GT m n e U
    (fun i x => F x i) 1 _ smooth)=> x ux.
  exact ((norm_class_continuous reg ux).1).
pose Id := hom_of_linear (linear_id J).
have bd : norm_bounded_linear HN O Id.
  exists 1; split; first exact: ler01.
  by move=> z; rewrite /Id hom_of_linearE /= mul1r; exact: euclidean_operator_le_hilbert_norm.
exists E; split.
- have go := @norm_class_postcompose_linear R T J J NT HN O GT GH GO U E Id 1 bd field.
  by apply: (norm_class_domain_agreement _ go)=> x _; rewrite /Id hom_of_linearE.
move=> x ux.
have law : gs (cols (M x)) (cols (E x)) by rewrite eqn; exact (rec0 x ux).
have span := positive_gram_schmidt_orthonormalisation law.
split=> //.
- apply: (@orthogonal_map_basis_criterion R T V A B hA hB m e basis orth
    (hom_as_linear (E x))).
  exact (orthonormalisation_orthonormal span).
move=> y; rewrite -!aer_horizontal_columns.
exact (iff_sym (orthonormalisation_span span y)).
Qed.
End HorizontalAssembly.
