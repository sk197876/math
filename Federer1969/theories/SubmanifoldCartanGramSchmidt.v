(** Federer (1969), 5.4.12, p. 634. Assemble the orthonormal Cartan
    frame as a regular map into the orthogonal group. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import TensorUP Hom AlgebraUP RealNormUP GrassmannAbbreviations
  FiniteCoordinates LinearBasis FiniteIndependence EuclideanLinearMaps OrthonormalFamilies OrthonormalisationUP
  OrthogonalMaps OrthogonalBasisCriteria EuclideanInnerProduct InnerProductUP InnerNorm
  HilbertFormCompactness AdjointLaws EuclideanAdjoint EuclideanHomOperator EuclideanHomInnerCharts
  EuclideanHomCompositionBound EuclideanEndomorphismAlgebra OsculatingOrthogonalFrame
  NormDifferentialUP NormRegularity NormRegularityOperations NormRegularityLinearMaps PositiveGramSchmidtUP
  PositiveGramSchmidtSealed PositiveGramSchmidtOrthonormal PositiveGramSchmidtSmooth
  EuclideanFrameAssemblySmooth.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CartanGramSchmidt.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n).
Local Notation A := (@euclidean_endomorphism_algebra R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation hON := (@euclidean_operator_norm_is_norm R n n).
Local Notation HN := (inner_norm (@euclidean_hom_inner_productP R n n)).
Local Notation hHN := (inner_norm_real_norm (@euclidean_hom_inner_productP R n n)).
Local Notation ad := (@euclidean_adjoint R n).

(** Source for [euclidean_frame_orthogonal_endomorphism]: 5.4.11,
    p. 633, the two inverse identities for an orthogonal endomorphism.
    Supporting lemma linking the Euclidean frame and algebra operations. *)
Lemma euclidean_frame_orthogonal_endomorphism (g : A) :
  is_orthogonal_map P P (hom_as_linear g) -> euclidean_orthogonal_endomorphism g.
Proof.
move=> hg.
have hL : cancel g (ad g).
  move=> y; apply: (inner_vectors_ext hP)=> x.
  rewrite euclidean_adjoint_pairing.
  exact (hg x y).
have hgI : injective g := can_inj hL.
have hR : cancel (ad g) g.
  move=> x.
  have [z hz] := euclidean_injective_surjective hgI x.
  by rewrite -hz hL.
split; apply: hom_ext=> x.
- change (hom_comp (ad g) g x = hom_of_linear (linear_id X) x).
  rewrite hom_compE hom_of_linearE; exact: hL.
change (hom_comp g (ad g) x = hom_of_linear (linear_id X) x).
rewrite hom_compE hom_of_linearE; exact: hR.
Qed.

(** Source for [submanifold_cartan_gram_schmidt]: 5.4.12, p. 634,
    the orthonormal local frame. Ordinary positive Gram--Schmidt retains
    the spans of the consecutive initial subfamilies. The finite class
    variant gives the operator norm needed in 5.4.11. *)
Theorem submanifold_cartan_gram_schmidt (U : X -> Prop)
    (e : 'I_n -> X) (F : X -> 'I_n -> X) :
  (forall x,U x -> norm_domain_interior N U x) ->
  is_basis e -> orthonormal_family P e ->
  (forall x,U x -> finite_independent (F x)) ->
  (forall i,norm_class hN hN U (fun x => F x i) k) ->
  exists (G : X -> 'I_n -> X) (g : X -> A),
    norm_class hN hON U g k /\
    (forall x,U x -> is_positive_gram_schmidt hP (F x) (G x)) /\
    (forall x,U x -> euclidean_orthogonal_endomorphism (g x)) /\
    forall x i, g x (e i) = G x i.
Proof.
move=> hOpen he heO hF hFc.
have hEach x : exists v : 'I_n -> X,
    U x -> is_positive_gram_schmidt hP (F x) v.
  case: (pselect (U x))=> hx.
  - exists (@PositiveGramSchmidt.family R X P hP n (F x) (hF x hx)).
    move=> _; exact: PositiveGramSchmidt.laws.
  exists (fun _=>0); by move=>/hx.
pose G x := projT1 (cid (hEach x)).
have hG x (hx : U x) : is_positive_gram_schmidt hP (F x) (G x) :=
  projT2 (cid (hEach x)) hx.
pose g x := euclidean_frame_assembly e (G x).
have hg x i : g x (e i) = G x i := euclidean_frame_assemblyE (G x) heO i.
have hGc i : norm_class hN hN U (fun x => G x i) k.
  exact (@positive_gram_schmidt_norm_class R X X N hN P hP n U
    (fun i x=>F x i) (fun i x=>G x i) k hG hFc i).
have hgH : norm_class hN hHN U g k.
  exact (@euclidean_frame_assembly_norm_class R X N hN n n e U (fun i x=>G x i) k hOpen hGc).
pose J := hom_of_linear (linear_id A).
have hJ : norm_bounded_linear HN ON J.
  exists 1; split; first exact: ler01.
  by move=> T; rewrite /J hom_of_linearE /= mul1r; exact: euclidean_operator_le_hilbert_norm.
have hgc := @norm_class_postcompose_linear R X A A N HN ON hN hHN hON U g J k hJ hgH.
exists G,g; split.
- apply: (norm_class_domain_agreement _ hgc)=> x _.
  by rewrite /J hom_of_linearE.
split; first exact hG.
split; last exact hg.
move=> x hx; apply: euclidean_frame_orthogonal_endomorphism.
apply: (@orthogonal_map_basis_criterion R X X P P hP hP n e he heO).
move=> i j; rewrite !hom_as_linearE !hg.
exact (orthonormalisation_orthonormal (positive_gram_schmidt_orthonormalisation (hG x hx)) i j).
Qed.
End CartanGramSchmidt.
