(** OpenAI (2026), Lemma 2.9. Compare the tangent
    frame to the differential of the parametrisation. *)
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

From OpenAI2026aer Require Import HorizontalGram.

From Allard Require Import AllardOrthogonalProjectors AllardHomInnerProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HorizontalProximity.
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

(** Source for [aer_horizontal_column_bound]: blueprint
    lt:gaussian and Federer (1969), 1.7.1, p. 28.
    Expand in the coordinate basis of the domain. *)
Lemma aer_horizontal_column_bound (L : J) (c : R) :
  (forall i, N (L (e i)) <= c) ->
  forall v, N (L v) <= m%:R*c*NT v.
Proof.
move=> cap v.
have sum : m%:R*c = \sum_(i < m) c by rewrite sumr_const card_ord -[RHS]mulr_natl.
rewrite -(hom_as_linearE L) {1}(@orthonormal_expansion R T A hA m e basis orth v)
  linear_sum.
apply: (le_trans (real_seminorm_sum GN.1 _)).
rewrite sum mulrC mulr_sumr; apply: ler_sum=> i _.
rewrite linearZ inner_normZ hom_as_linearE.
have cs := inner_cauchy hA v (e i).
rewrite (orthonormal_norm1 hA orth i) mulr1 in cs.
exact (ler_pM (normr_ge0 _) (inner_norm_nonnegative hB _) cs (cap i)).
Qed.

(** Source for [aer_horizontal_proximity]: blueprint
    lt:gaussian. The reference isometry can be taken
    to be the differential at the centre of the chart. *)
Theorem aer_horizontal_proximity :
  exists C : R, 1 <= C /\
  forall (M E Z : J) d, 0 <= d ->
    (forall v w, B (Z v) (Z w) = A v w) ->
    gs (cols M) (cols E) ->
    (forall v, N (M v-Z v) <= d*NT v) ->
    forall v, N (M v-E v) <= C*d*NT v.
Proof.
have [K [kn gram]] := @aer_horizontal_gram R V B hB m.
have mn := mulr_ge0 (ler0n R m) kn.
exists (1+m%:R*K); split; first by lra.
move=> M E Z d dn iso gs0 near v.
have oz : orthonormal_family B (cols Z).
  by move=> i j; rewrite /cols iso orth.
have close i : N (M (e i)-Z (e i)) <= d.
  by have := near (e i); rewrite (orthonormal_norm1 hA orth i) mulr1.
have bound := gram (cols M) (cols E) (cols Z) d gs0 oz dn close.
have cap i : N ((E-Z) (e i)) <= K*d.
  by rewrite (linB (hom_eval_linear _)); exact (bound i).
have hi := aer_horizontal_column_bound cap v.
rewrite (linB (hom_eval_linear _)) in hi.
have eqn : M v-E v = (M v-Z v) + -(E v-Z v) by rewrite opprB addrA subrK.
rewrite eqn; apply: (le_trans (inner_norm_triangle hB _ _)).
rewrite inner_normN mulrDl mul1r mulrDl -[m%:R*K*d]mulrA.
exact (lerD (near v) hi).
Qed.
End HorizontalProximity.
