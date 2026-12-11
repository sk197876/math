(** Federer (1969), 5.4.12, p. 634. The local orthogonal Cartan
    frame before applying the correction of 5.4.11. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom AlgebraUP ModuleQuotient GrassmannSubspaces
  GrassmannAbbreviations EuclideanInnerProduct InnerProductUP InnerNorm HilbertFormCompactness
  EuclideanEndomorphismAlgebra EuclideanHomOperator OsculatingOrthogonalFrame
  NormDifferentialUP NormRegularity NormDiffeomorphismUP EuclideanSubmanifoldUP TangentConeUP
  FiniteBasisComparison FiniteSpans FiniteSpanTransfer FinitePrefixes FiniteIndependence OrthonormalisationUP
  PositiveGramSchmidtUP.
From Federer Require Import SubmanifoldCartanChartFields SubmanifoldCartanReferencePlane
  SubmanifoldCartanSeedOperators SubmanifoldCartanGramSchmidt.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CartanOrthogonalFrames.
Variables (R : realType) (n m k : nat).
Local Notation X := (R_n R n).
Local Notation A := (@euclidean_endomorphism_algebra R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation hON := (@euclidean_operator_norm_is_norm R n n).
Local Notation ad := (@euclidean_endomorphism_adjoint R n).
Local Notation one := (alg_one A).
Local Notation mul := (alg_mul A).

(** Source for [cartan_linear_span_image]: 5.4.12, p. 634,
    the span of the first m transported frame vectors.
    Supporting description using finite linear combinations. *)
Lemma cartan_linear_span_image (T : A) (e : 'I_m -> X) (y : X) :
  in_finite_span (fun i=>T (e i)) y <->
    exists z, in_finite_span e z /\ T z=y.
Proof.
have hSum (c : 'I_m -> R) : T (\sum_i c i *: e i)=\sum_i c i *: T (e i).
  rewrite -[T _]hom_as_linearE linear_sum.
  apply: eq_bigr=> i _; by rewrite linearZ hom_as_linearE.
split.
- move=> [c ->]; exists (\sum_i c i *: e i); split; last exact: hSum.
  by exists c.
move=> [z [[c ->] <-]].
exists c; exact: hSum.
Qed.

(** Source for [submanifold_cartan_chart_frame]: 5.4.12, p. 634,
    the ordinary Cartan frame. The first m vectors span the actual
    tangent plane because positive Gram--Schmidt preserves each prefix.
    The finite class version records the loss of one chart derivative. *)
Theorem submanifold_cartan_chart_frame (B U V : set X) (a : X)
    (s t : X -> X) (Z : G X m) :
  @is_submanifold_straightening R n m k.+1 B a U V s t Z ->
  exists (p : A) (g : X -> A),
    ad p=p /\ mul p p=p /\
    (forall z, p z=z <-> grassmann_val Z z) /\
    (forall z, (one-p) z=z <-> forall w, grassmann_val Z w -> P z w=0) /\
    norm_class hN hON U g k /\
    (forall x,U x -> euclidean_orthogonal_endomorphism (g x)) /\
    forall x,U x -> B x -> forall y,
      norm_tangent_cone N B x y <-> exists z, p z=z /\ g x z=y.
Proof.
move=> hC.
have [hmn [e [he [heO hBasis]]]] := submanifold_cartan_reference_basis Z.
have [p [hpa [hpp [hpZ hqZ]]]] := submanifold_cartan_reference_projection Z.
have [D [E [_ [_ [hClass [hInv [hPair hSub]]]]]]] := submanifold_cartan_chart_fields hC.
have [S [hSi [hSc hSE]]] := @submanifold_cartan_seed_operators R n m k U Z p D
  (fun x=>E (s x)) hpp hpZ hqZ hInv hPair hClass.
have hOpen x (hx : U x) : norm_domain_interior N U x.
  exact ((@norm_class_continuous R X X N N hN hN U s k.+1
    (norm_diffeomorphism_forward_class (submanifold_straightening_diffeomorphism hC)) x hx).1).
have [G [g [hgc [hRec [hgO hgE]]]]] := @submanifold_cartan_gram_schmidt R n k U e
  (fun x i=>S x (e i)) hOpen he heO
  (fun x hx=>finite_independent_map (hSi x hx) (finite_basis_independent he))
  (fun i=>hSc (e i)).
have hImg (T : A) y :
    (exists z, grassmann_val Z z /\ T z=y) <->
    in_finite_span (family_prefix hmn (fun i=>T (e i))) y.
  rewrite (cartan_linear_span_image T (family_prefix hmn e)).
  split.
  - move=> [z [hz <-]]; exists z; split=> //.
    exact ((hBasis z).1 hz).
  move=> [z [hz <-]]; exists z; split=> //.
  exact ((hBasis z).2 hz).
exists p,g; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //.
move=> x hx hBx y.
have hRecx := positive_gram_schmidt_orthonormalisation (hRec x hx).
have hPrefix := @orthonormalisation_prefix_span R X P n (fun i=>S x (e i)) (G x)
  hRecx m hmn y.
have hGe : in_finite_span (family_prefix hmn (G x)) y <->
    in_finite_span (family_prefix hmn (fun i=>g x (e i))) y.
  apply: finite_span_extensional=> i.
  exact: esym (hgE x (widen_ord hmn i)).
have hSeedEq : in_finite_span (family_prefix hmn (fun i=>E (s x) (e i))) y <->
    in_finite_span (family_prefix hmn (fun i=>S x (e i))) y.
  apply: finite_span_extensional=> i.
  apply: esym; apply: hSE; apply/(hBasis _).
  exists (fun j=>(j == i)%:R).
  rewrite (bigD1 i) //= eqxx scale1r big1 ?addr0 // => j hj.
  by rewrite (negbTE hj) scale0r.
rewrite (hSub x hx hBx y).1 hImg hSeedEq hPrefix hGe -hImg.
split.
- move=> [z [hz <-]]; exists z; split=> //; exact: (hpZ z).2.
move=> [z [hz <-]]; exists z; split=> //; exact: (hpZ z).1.
Qed.
End CartanOrthogonalFrames.
